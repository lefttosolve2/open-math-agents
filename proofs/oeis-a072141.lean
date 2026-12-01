import OMAStatements.S_oeis_a072141
import Mathlib

namespace Dev

open Nat

/-- decimal reversal -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- number of digits -/
def numd (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- digit access -/
def dgt (n j : ℕ) : ℕ := n / 10 ^ j % 10

lemma dgt_lt (n j : ℕ) : dgt n j < 10 := Nat.mod_lt _ (by norm_num)

lemma ofDigits_lt (L : List ℕ) (h : ∀ a ∈ L, a < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons hd tl ih =>
    rw [Nat.ofDigits_cons]
    have hhd : hd < 10 := h hd (List.mem_cons_self)
    have htl := ih (fun a ha => h a (List.mem_cons_of_mem hd ha))
    rw [List.length_cons, pow_succ]
    omega

lemma rev_lt (n d : ℕ) (h : (Nat.digits 10 n).length ≤ d) :
    rev n < 10 ^ d := by
  unfold rev
  have hlt : Nat.ofDigits 10 (Nat.digits 10 n).reverse < 10 ^ ((Nat.digits 10 n).reverse).length := by
    apply ofDigits_lt
    intro a ha
    rw [List.mem_reverse] at ha
    exact Nat.digits_lt_base (b := 10) (m := n) (by norm_num) ha
  rw [List.length_reverse] at hlt
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) h)

lemma numd_pos (n : ℕ) (hn : n ≠ 0) : 0 < numd n := by
  unfold numd
  rw [List.length_pos_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr hn

lemma numd_le_iff (x d : ℕ) (hx : x ≠ 0) : numd x ≤ d ↔ x < 10 ^ d := by
  unfold numd
  rw [Nat.length_digits 10 x (by norm_num) hx]
  constructor
  · intro h
    have : Nat.log 10 x < d := by omega
    exact Nat.lt_pow_of_log_lt (by norm_num) this
  · intro h
    have h2 : Nat.log 10 x < d := by
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_of_le_log hx hc
      omega
    omega

lemma numd_step_le (n : ℕ) : numd (n - rev n + (rev n - n)) ≤ numd n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [numd, rev]
  have H : n - rev n + (rev n - n) < 10 ^ numd n := by
    by_cases hr : rev n ≤ n
    · have e : n - rev n + (rev n - n) = n - rev n := by simp [Nat.sub_eq_zero_of_le hr]
      rw [e]
      have h1 : n - rev n ≤ n := Nat.sub_le _ _
      have h2 : n < 10 ^ numd n := (numd_le_iff n (numd n) hn).mp le_rfl
      omega
    · push_neg at hr
      have e : n - rev n + (rev n - n) = rev n - n := by
        have h0 : n - rev n = 0 := by omega
        rw [h0]; simp
      rw [e]
      have h1 : rev n - n ≤ rev n := Nat.sub_le _ _
      have h2 : rev n < 10 ^ numd n := rev_lt n (numd n) le_rfl
      omega
  by_cases h0 : n - rev n + (rev n - n) = 0
  · rw [h0]; unfold numd; simp
  · exact (numd_le_iff _ _ h0).mpr H

-- digits of the reversal
lemma digits_rev (x : ℕ) (hx : x % 10 ≠ 0) :
    Nat.digits 10 (rev x) = (Nat.digits 10 x).reverse := by
  unfold rev
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro a ha
    rw [List.mem_reverse] at ha
    exact Nat.digits_lt_base (b := 10) (m := x) (by norm_num) ha
  · intro hne
    -- last of reverse = first of digits = x % 10
    have hx0 : x ≠ 0 := fun h => hx (by rw [h])
    have hlen : 0 < (Nat.digits 10 x).length := by
      rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hx0
    have e : (Nat.digits 10 x).reverse.getLast hne = x % 10 := by
      rw [List.getLast_eq_getElem, List.getElem_eq_getD (0 : ℕ), List.length_reverse]
      rw [List.getD_reverse ((Nat.digits 10 x).length - 1)
            (show (Nat.digits 10 x).length - 1 < (Nat.digits 10 x).length from by omega)]
      rw [Nat.sub_self]
      rw [Nat.getD_digits x 0 (by norm_num : 2 ≤ 10)]
      simp
    rw [e]
    exact hx

-- rev has same digit count as x when x % 10 ≠ 0
lemma numd_rev (x : ℕ) (hx : x % 10 ≠ 0) : numd (rev x) = numd x := by
  unfold numd
  rw [digits_rev x hx, List.length_reverse]

-- master mirror lemma: digit j of rev x = digit (d-1-j) of x
lemma rev_dgt (x : ℕ) (hx : x % 10 ≠ 0) (j : ℕ) (hj : j < numd x) :
    dgt (rev x) j = dgt x (numd x - 1 - j) := by
  have hj' : j < (Nat.digits 10 x).length := hj
  unfold dgt
  rw [← Nat.getD_digits (rev x) j (by norm_num : 2 ≤ 10),
      ← Nat.getD_digits x (numd x - 1 - j) (by norm_num : 2 ≤ 10)]
  show (Nat.digits 10 (rev x)).getD j 0 = (Nat.digits 10 x).getD ((Nat.digits 10 x).length - 1 - j) 0
  rw [digits_rev x hx, List.getD_reverse j hj']

-- x / 10^j unfolds one digit
lemma div_step (x j : ℕ) : x / 10 ^ j = 10 * (x / 10 ^ (j + 1)) + dgt x j := by
  unfold dgt
  have h := Nat.div_add_mod (x / 10 ^ j) 10
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
  omega




lemma lead_lt10 (x : ℕ) (hx : x ≠ 0) : x / 10 ^ (numd x - 1) < 10 := by
  have h2 : x < 10 ^ numd x := (numd_le_iff x (numd x) hx).mp le_rfl
  have e : 10 ^ numd x = 10 * 10 ^ (numd x - 1) := by
    have hp := numd_pos x hx
    rw [← pow_succ']; congr 1; omega
  rw [e] at h2
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact h2

lemma lead_pos (x : ℕ) (hx : x ≠ 0) : 0 < x / 10 ^ (numd x - 1) := by
  have hp := numd_pos x hx
  have hlog : Nat.log 10 x = numd x - 1 := by
    unfold numd
    rw [Nat.length_digits 10 x (by norm_num) hx]; omega
  have h := Nat.pow_log_le_self 10 hx
  rw [hlog] at h
  exact Nat.div_pos h (by positivity)

-- last digit of rev x = leading digit of x (always)
lemma rev_mod (x : ℕ) (hx : x ≠ 0) : rev x % 10 = x / 10 ^ (numd x - 1) := by
  have hlen : 0 < (Nat.digits 10 x).length := by
    rw [List.length_pos_iff]; exact Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have hd : (Nat.digits 10 x).reverse.head
      (List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx)) = x / 10 ^ (numd x - 1) := by
    rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_eq_getD (0 : ℕ),
        Nat.getD_digits x ((Nat.digits 10 x).length - 1) (by norm_num : 2 ≤ 10)]
    have hlt : x / 10 ^ ((Nat.digits 10 x).length - 1) < 10 := by
      have := lead_lt10 x hx
      unfold numd at this; exact this
    rw [Nat.mod_eq_of_lt hlt]
    unfold numd
    rfl
  -- reverse(digits) = head :: tail; ofDigits of it = head + 10 * ofDigits tail
  unfold rev
  have hcon : (Nat.digits 10 x).reverse =
      (Nat.digits 10 x).reverse.head
        (List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx)) ::
        (Nat.digits 10 x).reverse.tail := by
    rw [List.cons_head_tail]
  conv_lhs => rw [hcon, Nat.ofDigits_cons]
  rw [hd]
  have hlt : x / 10 ^ (numd x - 1) < 10 := lead_lt10 x hx
  omega

/-- the map -/
def step (n : ℕ) : ℕ := n - rev n + (rev n - n)

def ExactPeriod (n k : ℕ) : Prop :=
  (step^[k]) n = n ∧ ∀ j : ℕ, 0 < j → j < k → (step^[j]) n ≠ n

lemma step_zero : step 0 = 0 := by
  simp [step, rev]

-- on a d-digit element x with l := x%10 ≠ 0: rev x has d digits, leading l, last h
lemma rev_facts (x d : ℕ) (hx : x ≠ 0) (hd : numd x = d) (hl : x % 10 ≠ 0) :
    10 ^ (d - 1) ≤ rev x ∧ rev x < 10 ^ d ∧ rev x / 10 ^ (d - 1) = x % 10 := by
  have hdge : 1 ≤ d := by rw [← hd]; exact numd_pos x hx
  have hnumd : numd (rev x) = d := by rw [← hd]; exact numd_rev x hl
  have hrz : rev x ≠ 0 := by
    intro h
    rw [h] at hnumd
    have e0 : numd 0 = 0 := by simp [numd]
    rw [e0] at hnumd
    have := numd_pos x hx
    omega
  have h1 : 10 ^ (d - 1) ≤ rev x := by
    have hlog : Nat.log 10 (rev x) = numd (rev x) - 1 := by
      unfold numd
      rw [Nat.length_digits 10 (rev x) (by norm_num) hrz]; omega
    have h := Nat.pow_log_le_self 10 hrz
    rw [hlog, hnumd] at h; exact h
  have h2 : rev x < 10 ^ d := by
    rw [← hnumd]
    exact (numd_le_iff (rev x) (numd (rev x)) hrz).mp le_rfl
  have h3 : rev x / 10 ^ (d - 1) = x % 10 := by
    have hdgt : dgt (rev x) (d - 1) = x % 10 := by
      have h := rev_dgt x hl (d - 1) (by
        have := numd_pos x hx
        rw [← hd]; omega)
      have e : numd x - 1 - (d - 1) = 0 := by
        have := numd_pos x hx; omega
      rw [e] at h
      convert h
      unfold dgt; simp
    have hl10 : rev x / 10 ^ (d - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have e : 10 ^ d = 10 * 10 ^ (d - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [← e]; exact h2
    unfold dgt at hdgt
    rw [Nat.mod_eq_of_lt hl10] at hdgt
    exact hdgt
  exact ⟨h1, h2, h3⟩


/-- per-element relation pack: x a cycle element, x' = step x, same digit count -/
lemma os (x : ℕ) (hx : x ≠ 0) (hx' : step x ≠ 0) (hd : numd (step x) = numd x)
    (hxl : x % 10 ≠ 0) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 8 ∧
      (x / 10 ^ (numd x - 1) = x % 10 + D ∨ x % 10 = x / 10 ^ (numd x - 1) + D) ∧
      step x % 10 + D = 10 ∧
      (step x / 10 ^ (numd x - 1) + 1 = D ∨ step x / 10 ^ (numd x - 1) = D) ∧
      (x / 10 ^ (numd x - 1) < x % 10 → x + step x = rev x) ∧
      (x % 10 < x / 10 ^ (numd x - 1) → rev x + step x = x) := by
  set B := 10 ^ (numd x - 1) with Bdef
  set h := x / B with hdef
  set l := x % 10 with ldef
  set x' := step x with x'def
  set h' := x' / B with h'def
  set l' := x' % 10 with l'def
  have hB : 0 < B := by positivity
  have hpos : 1 ≤ numd x := numd_pos x hx
  obtain ⟨k, hk⟩ : ∃ k, numd x = k + 1 := ⟨numd x - 1, by omega⟩
  have h10d : 10 ^ numd x = 10 * B := by
    rw [hk, pow_succ, Bdef, hk]
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]
  have h9 : h < 10 := lead_lt10 x hx
  have h1 : 1 ≤ h := lead_pos x hx
  have hl9 : l < 10 := Nat.mod_lt _ (by norm_num)
  have hl1 : 1 ≤ l := by omega
  have ⟨hr1, hr2, hr3⟩ := rev_facts x (numd x) hx rfl hxl
  have hrevB' : rev x / B = l := hr3
  have hrevBl : l * B + rev x % B = rev x := by
    have := Nat.div_add_mod (rev x) B
    rw [hrevB', mul_comm] at this
    exact this
  have hrevr : rev x % B < B := Nat.mod_lt _ hB
  have hxB : h * B + x % B = x := by
    have := Nat.div_add_mod x B
    rw [← hdef, mul_comm] at this
    exact this
  have hX : x % B < B := Nat.mod_lt _ hB
  have hx'B : h' * B + x' % B = x' := by
    have := Nat.div_add_mod x' B
    rw [← h'def, mul_comm] at this
    exact this
  have hX' : x' % B < B := Nat.mod_lt _ hB
  -- expanded bounds
  have eLp : (l + 1) * B = l * B + B := by rw [Nat.add_mul, Nat.one_mul]
  have eHp : (h + 1) * B = h * B + B := by rw [Nat.add_mul, Nat.one_mul]
  have hrevlt : rev x < l * B + B := by omega
  have hxlt : x < h * B + B := by omega
  have hrev10 : rev x % 10 = h := rev_mod x hx
  have hstepdef : x' = x - rev x + (rev x - x) := rfl
  -- h ≠ l
  have hne : h ≠ l := by
    intro heq
    rw [← heq] at hrevB' hrevBl
    have hsteplt : x' < B := by omega
    have hcon : numd x' ≤ numd x - 1 := by
      rcases eq_or_ne x' 0 with hz | hz
      · rw [hz]
        have h0 : numd 0 = 0 := by simp [numd]
        omega
      · have := (numd_le_iff x' (numd x - 1) hz).mpr (by rwa [Bdef] at hsteplt)
        omega
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- σ+ : h < l, so rev x > x, x' = rev x - x, D = l - h
    have hmul : h * B + B ≤ l * B := by
      have := Nat.mul_le_mul_right B (by omega : h + 1 ≤ l)
      rw [eHp] at this; exact this
    have hrevx : rev x > x := by omega
    have hxs : x' = rev x - x := by omega
    refine ⟨l - h, by omega, by omega, Or.inr (by omega), ?_, ?_, ?_, ?_⟩
    · omega
    · have e1 : (l - h + 1) * B = l * B + B - h * B := by
        rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]; omega
      have e2 : (l - h - 1) * B = l * B - (h * B + B) := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]; omega
      have hhi : x' < (l - h + 1) * B := by rw [e1]; omega
      have hlo : (l - h - 1) * B < x' := by rw [e2]; omega
      have hb1 : h' ≤ l - h := by
        have : h' * B < (l - h + 1) * B := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      have hb2 : l - h - 1 < h' + 1 := by
        have e3 : (h' + 1) * B = h' * B + B := by rw [Nat.add_mul, Nat.one_mul]
        have : x' < (h' + 1) * B := by rw [e3]; omega
        have : (l - h - 1) * B < (h' + 1) * B := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      omega
    · intro; omega
    · intro hc; omega
  · -- σ- : l < h, so x > rev x, x' = x - rev x, D = h - l
    have hmul : l * B + B ≤ h * B := by
      have := Nat.mul_le_mul_right B (by omega : l + 1 ≤ h)
      rw [eLp] at this; exact this
    have hxrev : x > rev x := by omega
    have hxs : x' = x - rev x := by omega
    refine ⟨h - l, by omega, by omega, Or.inl (by omega), ?_, ?_, ?_, ?_⟩
    · omega
    · have e1 : (h - l + 1) * B = h * B + B - l * B := by
        rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]; omega
      have e2 : (h - l - 1) * B = h * B - (l * B + B) := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]; omega
      have hhi : x' < (h - l + 1) * B := by rw [e1]; omega
      have hlo : (h - l - 1) * B < x' := by rw [e2]; omega
      have hb1 : h' ≤ h - l := by
        have : h' * B < (h - l + 1) * B := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      have hb2 : h - l - 1 < h' + 1 := by
        have e3 : (h' + 1) * B = h' * B + B := by rw [Nat.add_mul, Nat.one_mul]
        have : x' < (h' + 1) * B := by rw [e3]; omega
        have : (h - l - 1) * B < (h' + 1) * B := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      omega
    · intro hc; omega
    · intro; omega

end Dev

namespace Dev
lemma msd (x P : ℕ) (hP : 0 < P) : x % (10 * P) = x % P + (x / P % 10) * P := by
  have e1 : (10 * P) * (x / (10 * P)) + x % (10 * P) = x := Nat.div_add_mod x (10 * P)
  have e2 : P * (x / P) + x % P = x := Nat.div_add_mod x P
  have e3 : 10 * (x / P / 10) + x / P % 10 = x / P := Nat.div_add_mod (x / P) 10
  have e4 : x / P / 10 = x / (10 * P) := by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  rw [e4] at e3
  have e5 : P * (x / P) + x % P = x := e2
  rw [← e3] at e5
  rw [Nat.left_distrib] at e5
  have n1 : P * (10 * (x / (10 * P))) = (10 * P) * (x / (10 * P)) := by ring
  have n2 : P * (x / P % 10) = (x / P % 10) * P := by ring
  rw [n1, n2] at e5
  omega

lemma maml (M K r : ℕ) (hr : r < M) : (M * K + r) % M = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma amod (B C M : ℕ) (hM : 0 < M) :
    (B + C) % M + (if M ≤ B % M + C % M then 1 else 0) * M = B % M + C % M := by
  have eB := Nat.div_add_mod B M
  have eC := Nat.div_add_mod C M
  have hB := Nat.mod_lt B hM
  have hC := Nat.mod_lt C hM
  rcases lt_or_ge (B % M + C % M) M with hlt | hge
  · rw [if_neg (not_le.mpr hlt)]; simp
    have e : B + C = M * (B / M + C / M) + (B % M + C % M) := by
      rw [Nat.left_distrib]; omega
    rw [e, maml _ _ _ hlt]
  · rw [if_pos hge]
    have e : B + C = M * (B / M + C / M + 1) + (B % M + C % M - M) := by
      rw [Nat.left_distrib, Nat.left_distrib]; omega
    have h1 : B % M + C % M - M < M := by omega
    rw [e, maml _ _ _ h1]; omega

lemma col_add (A B C P M : ℕ) (hPM : M = 10 * P) (hP : 0 < P) (h : A = B + C) :
    A / P % 10 + 10 * (if M ≤ B % M + C % M then 1 else 0)
      = B / P % 10 + C / P % 10 + (if P ≤ B % P + C % P then 1 else 0) := by
  have eA := msd A P hP
  have eB := msd B P hP
  have eC := msd C P hP
  have mP := amod B C P hP
  have mM := amod B C M (by omega)
  have hAM : A % M = (B + C) % M := by rw [h]
  have hAP : A % P = (B + C) % P := by rw [h]
  rw [← hPM] at eA eB eC
  have key : (A / P % 10 + 10 * (if M ≤ B % M + C % M then 1 else 0)) * P
      = (B / P % 10 + C / P % 10 + (if P ≤ B % P + C % P then 1 else 0)) * P := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have hconv : (if M ≤ B % M + C % M then 1 else 0) * M
        = (10 * (if M ≤ B % M + C % M then 1 else 0)) * P := by
      rw [hPM]; ring
    rw [hconv] at mM
    omega
  exact Nat.mul_right_cancel hP key


lemma L2 (p0 q0 p1 q1 p2 q2 c02 c12 c22 g02 g12 g22 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9) (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc02 : c02 ≤ 1) (bc12 : c12 ≤ 1) (bc22 : c22 ≤ 1)
    (bg02 : g02 ≤ 1) (bg12 : g12 ≤ 1) (bg22 : g22 ≤ 1)
    (E01 : p0 + 10 * c02 = q0 + q1 + 1)
    (E11 : q1 + 10 * c12 = p1 + q2 + 1)
    (E21 : q2 + 10 * c22 = p2 + q0 + 1)
    (F02 : q0 = p0 + p1 + g02)
    (F12 : p1 + 10 = q1 + p2 + g12)
    (F22 : p2 = q2 + p0 + g22)
    : p0 = 3 ∧ q0 = 6 ∧ p1 = 2 ∧ q1 = 6 ∧ p2 = 6 ∧ q2 = 3 ∧
      c02 = 1 ∧ c12 = 0 ∧ c22 = 1 ∧ g02 = 1 ∧ g12 = 0 ∧ g22 = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc02 with h | h <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc12 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc22 with h2 | h2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg02 with h3 | h3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg12 with h4 | h4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg22 with h5 | h5 <;>
  subst h h1 h2 h3 h4 h5 <;> omega

lemma L3 (r0 s0 r1 s1 r2 s2 c03 c13 c23 g03 g13 g23 : ℕ)
    (br0 : r0 ≤ 9) (bs0 : s0 ≤ 9) (br1 : r1 ≤ 9) (bs1 : s1 ≤ 9)
    (br2 : r2 ≤ 9) (bs2 : s2 ≤ 9)
    (bc03 : c03 ≤ 1) (bc13 : c13 ≤ 1) (bc23 : c23 ≤ 1)
    (bg03 : g03 ≤ 1) (bg13 : g13 ≤ 1) (bg23 : g23 ≤ 1)
    (E01 : r0 + 10 * c03 = s0 + s1 + 1)
    (E11 : s1 + 10 * c13 = r1 + s2)
    (E21 : s2 + 10 * c23 = r2 + s0 + 1)
    (F01 : s0 + 10 = r0 + r1 + g03)
    (F11 : r1 = s1 + r2 + g13)
    (F21 : r2 = s2 + r0 + g23)
    : r0 = 5 ∧ s0 = 4 ∧ r1 = 8 ∧ s1 = 0 ∧ r2 = 7 ∧ s2 = 2 ∧
      c03 = 0 ∧ c13 = 1 ∧ c23 = 1 ∧ g03 = 1 ∧ g13 = 1 ∧ g23 = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc03 with h | h <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc13 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc23 with h2 | h2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg03 with h3 | h3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg13 with h4 | h4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg23 with h5 | h5 <;>
  subst h h1 h2 h3 h4 h5 <;> omega

lemma L4 (t0 u0 t1 u1 t2 u2 c04 c14 c24 g04 g14 g24 : ℕ)
    (bt0 : t0 ≤ 9) (bu0 : u0 ≤ 9) (bt1 : t1 ≤ 9) (bu1 : u1 ≤ 9)
    (bt2 : t2 ≤ 9) (bu2 : u2 ≤ 9)
    (bc04 : c04 ≤ 1) (bc14 : c14 ≤ 1) (bc24 : c24 ≤ 1)
    (bg04 : g04 ≤ 1) (bg14 : g14 ≤ 1) (bg24 : g24 ≤ 1)
    (E01 : t0 + 10 * c04 = u0 + u1)
    (E11 : u1 + 10 * c14 = t1 + u2 + 1)
    (E21 : u2 + 10 * c24 = t2 + u0 + 1)
    (F01 : u0 + 10 = t0 + t1 + g04)
    (F11 : t1 + 10 = u1 + t2 + g14)
    (F21 : t2 = u2 + t0 + g24)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc04 with h | h <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc14 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc24 with h2 | h2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg04 with h3 | h3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg14 with h4 | h4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg24 with h5 | h5 <;>
  subst h h1 h2 h3 h4 h5 <;> omega
lemma cble (P : Prop) [Decidable P] : (if P then (1:ℕ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma pm1 {d : ℕ} (h : 4 ≤ d) : 10 ^ d = 10 * 10 ^ (d - 1) := by
  conv_lhs => rw [show d = d - 1 + 1 by omega]
  rw [pow_succ, mul_comm]
lemma pm2 {d : ℕ} (h : 4 ≤ d) : 10 ^ (d - 1) = 10 * 10 ^ (d - 2) := by
  conv_lhs => rw [show d - 1 = d - 2 + 1 by omega]
  rw [pow_succ, mul_comm]
lemma pm3 {d : ℕ} (h : 4 ≤ d) : 10 ^ (d - 2) = 10 * 10 ^ (d - 3) := by
  conv_lhs => rw [show d - 2 = d - 3 + 1 by omega]
  rw [pow_succ, mul_comm]
lemma pm4 {d : ℕ} (h : 4 ≤ d) : 10 ^ (d - 3) = 10 * 10 ^ (d - 4) := by
  conv_lhs => rw [show d - 3 = d - 4 + 1 by omega]
  rw [pow_succ, mul_comm]

-- full staged orbit-C kill, elements as vars, mirrors as hyps
lemma coreC (y0 y1 y2 R0 R1 R2 d : ℕ)
    (hd : 8 ≤ d)
    (o0 : y0 / 10 ^ (d - 1) = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10 ^ (d - 1) = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10 ^ (d - 1) = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (mA10 : R0 % 10 = y0 / 10 ^ (d - 1))
    (mA11 : R1 % 10 = y1 / 10 ^ (d - 1))
    (mA12 : R2 % 10 = y2 / 10 ^ (d - 1))
    (mA20 : R0 / 10 % 10 = y0 / 10 ^ (d - 2) % 10)
    (mA21 : R1 / 10 % 10 = y1 / 10 ^ (d - 2) % 10)
    (mA22 : R2 / 10 % 10 = y2 / 10 ^ (d - 2) % 10)
    (mA30 : R0 / 100 % 10 = y0 / 10 ^ (d - 3) % 10)
    (mA31 : R1 / 100 % 10 = y1 / 10 ^ (d - 3) % 10)
    (mA32 : R2 / 100 % 10 = y2 / 10 ^ (d - 3) % 10)
    (mA40 : R0 / 1000 % 10 = y0 / 10 ^ (d - 4) % 10)
    (mA41 : R1 / 1000 % 10 = y1 / 10 ^ (d - 4) % 10)
    (mA42 : R2 / 1000 % 10 = y2 / 10 ^ (d - 4) % 10)
    (mB10 : R0 / 10 ^ (d - 1) % 10 = y0 % 10)
    (mB11 : R1 / 10 ^ (d - 1) % 10 = y1 % 10)
    (mB12 : R2 / 10 ^ (d - 1) % 10 = y2 % 10)
    (mB20 : R0 / 10 ^ (d - 2) % 10 = y0 / 10 % 10)
    (mB21 : R1 / 10 ^ (d - 2) % 10 = y1 / 10 % 10)
    (mB22 : R2 / 10 ^ (d - 2) % 10 = y2 / 10 % 10)
    (mB30 : R0 / 10 ^ (d - 3) % 10 = y0 / 100 % 10)
    (mB31 : R1 / 10 ^ (d - 3) % 10 = y1 / 100 % 10)
    (mB32 : R2 / 10 ^ (d - 3) % 10 = y2 / 100 % 10)
    (mB40 : R0 / 10 ^ (d - 4) % 10 = y0 / 1000 % 10)
    (mB41 : R1 / 10 ^ (d - 4) % 10 = y1 / 1000 % 10)
    (mB42 : R2 / 10 ^ (d - 4) % 10 = y2 / 1000 % 10)
    : False := by
  have h4 : (4:ℕ) ≤ d := le_trans (show (4:ℕ) ≤ 8 by norm_num) hd
  have hPM1 := pm1 h4
  have hPM2 := pm2 h4
  have hPM3 := pm3 h4
  have hPM4 := pm4 h4
  have hP1 : 0 < 10 ^ (d - 1) := by positivity
  have hP2 : 0 < 10 ^ (d - 2) := by positivity
  have hP3 : 0 < 10 ^ (d - 3) := by positivity
  have hP4 : 0 < 10 ^ (d - 4) := by positivity
  -- residue bounds for symbolic-power residues
  have bs0 : y0 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  have bs1 : y1 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  have bs2 : y2 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  have br0 : R0 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  have bt1 : R1 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  have bt2 : R2 % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ hP1
  -- LEVEL 1 carries
  have c00 := col_add R0 y0 y1 1 10 rfl (by norm_num) e0
  have c01 := col_add y1 R1 y2 1 10 rfl (by norm_num) e1
  have c02x := col_add y2 R2 y0 1 10 rfl (by norm_num) e2
  simp only [Nat.div_one] at c00 c01 c02x
  rw [mA10, o0, o1, o3] at c00
  rw [mA11, o2, o3, o5] at c01
  rw [mA12, o4, o5, o1] at c02x
  have z0 : (if (1:ℕ) ≤ y0 % 1 + y1 % 1 then 1 else 0) ≤ 1 := cble _
  have z1 : (if (1:ℕ) ≤ R1 % 1 + y2 % 1 then 1 else 0) ≤ 1 := cble _
  have z2 : (if (1:ℕ) ≤ R2 % 1 + y0 % 1 then 1 else 0) ≤ 1 := cble _
  have v10 : (if (10:ℕ) ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v11 : (if (10:ℕ) ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := mA11
    have e2 := o2
    have e3 := o5
    clear * - e1 e2 e3
    exact if_pos (by omega)
  have v12 : (if (10:ℕ) ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := mA12
    have e2 := o4
    have e3 := o1
    clear * - e1 e2 e3
    exact if_pos (by omega)
  have hh0 : y0 / 10 ^ (d - 1) % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 ^ (d - 1) < 10), o0]
  have hh1 : y1 / 10 ^ (d - 1) % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 ^ (d - 1) < 10), o2]
  have hh2 : y2 / 10 ^ (d - 1) % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 ^ (d - 1) < 10), o4]
  have c10 := col_add R0 y0 y1 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e0
  have c11 := col_add y1 R1 y2 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e1
  have c12 := col_add y2 R2 y0 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e2
  rw [mB10, o1, hh0, hh1] at c10
  rw [hh1, mB11, o3, hh2] at c11
  rw [hh2, mB12, o5, hh0] at c12
  have id0 : (if 10 ^ d ≤ y0 % 10 ^ d + y1 % 10 ^ d then 1 else 0) ≤ 1 := cble _
  have id1 : (if 10 ^ d ≤ R1 % 10 ^ d + y2 % 10 ^ d then 1 else 0) ≤ 1 := cble _
  have id2 : (if 10 ^ d ≤ R2 % 10 ^ d + y0 % 10 ^ d then 1 else 0) ≤ 1 := cble _
  have ig10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig12 : (if 10 ^ (d - 1) ≤ R2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have g10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) = 0 := by
    have e1 := c10
    have e2 := ig10
    clear * - e1 e2
    omega
  have g11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) = 1 := by
    have e1 := c11
    have e2 := ig11
    clear * - e1 e2
    omega
  have g12 : (if 10 ^ (d - 1) ≤ R2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) = 0 := by
    have e1 := c12
    have e2 := ig12
    clear * - e1 e2
    omega
  -- LEVEL 2
  have c110 := col_add R0 y0 y1 10 100 rfl (by norm_num) e0
  have c111 := col_add y1 R1 y2 10 100 rfl (by norm_num) e1
  have c112 := col_add y2 R2 y0 10 100 rfl (by norm_num) e2
  rw [mA20, v10] at c110
  rw [mA21, v11] at c111
  rw [mA22, v12] at c112
  have c20 := col_add R0 y0 y1 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e0
  have c21 := col_add y1 R1 y2 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e1
  have c22 := col_add y2 R2 y0 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e2
  rw [mB20, g10] at c20
  rw [mB21, g11] at c21
  rw [mB22, g12] at c22
  obtain ⟨vp0, vq0, vp1, vq1, vp2, vq2, w20, w21, w22, u20, u21, u22⟩ := L2
    (y0 / 10 ^ (d - 2) % 10) (y0 / 10 % 10) (y1 / 10 ^ (d - 2) % 10) (y1 / 10 % 10)
    (y2 / 10 ^ (d - 2) % 10) (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0)
    (if 10 ^ (d - 2) ≤ y0 % 10 ^ (d - 2) + y1 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ R1 % 10 ^ (d - 2) + y2 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ R2 % 10 ^ (d - 2) + y0 % 10 ^ (d - 2) then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _) (cble _) (cble _) (cble _) (cble _) (cble _)
    c110 c111 c112 c20 c21 c22
  -- LEVEL 3
  have c210 := col_add R0 y0 y1 100 1000 rfl (by norm_num) e0
  have c211 := col_add y1 R1 y2 100 1000 rfl (by norm_num) e1
  have c212 := col_add y2 R2 y0 100 1000 rfl (by norm_num) e2
  rw [mA30, w20] at c210
  rw [mA31, w21] at c211
  rw [mA32, w22] at c212
  have c30 := col_add R0 y0 y1 (10 ^ (d - 3)) (10 ^ (d - 2)) hPM3 hP3 e0
  have c31 := col_add y1 R1 y2 (10 ^ (d - 3)) (10 ^ (d - 2)) hPM3 hP3 e1
  have c32 := col_add y2 R2 y0 (10 ^ (d - 3)) (10 ^ (d - 2)) hPM3 hP3 e2
  rw [mB30, u20] at c30
  rw [mB31, u21] at c31
  rw [mB32, u22] at c32
  obtain ⟨vr0, vs0, vr1, vs1, vr2, vs2, w30, w31, w32, u30, u31, u32⟩ := L3
    (y0 / 10 ^ (d - 3) % 10) (y0 / 100 % 10) (y1 / 10 ^ (d - 3) % 10) (y1 / 100 % 10)
    (y2 / 10 ^ (d - 3) % 10) (y2 / 100 % 10)
    (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0)
    (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0)
    (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0)
    (if 10 ^ (d - 3) ≤ y0 % 10 ^ (d - 3) + y1 % 10 ^ (d - 3) then 1 else 0)
    (if 10 ^ (d - 3) ≤ R1 % 10 ^ (d - 3) + y2 % 10 ^ (d - 3) then 1 else 0)
    (if 10 ^ (d - 3) ≤ R2 % 10 ^ (d - 3) + y0 % 10 ^ (d - 3) then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _) (cble _) (cble _) (cble _) (cble _) (cble _)
    c210 c211 c212 c30 c31 c32
  -- LEVEL 4
  have c310 := col_add R0 y0 y1 1000 10000 rfl (by norm_num) e0
  have c311 := col_add y1 R1 y2 1000 10000 rfl (by norm_num) e1
  have c312 := col_add y2 R2 y0 1000 10000 rfl (by norm_num) e2
  rw [mA40, w30] at c310
  rw [mA41, w31] at c311
  rw [mA42, w32] at c312
  have c40 := col_add R0 y0 y1 (10 ^ (d - 4)) (10 ^ (d - 3)) hPM4 hP4 e0
  have c41 := col_add y1 R1 y2 (10 ^ (d - 4)) (10 ^ (d - 3)) hPM4 hP4 e1
  have c42 := col_add y2 R2 y0 (10 ^ (d - 4)) (10 ^ (d - 3)) hPM4 hP4 e2
  rw [mB40, u30] at c40
  rw [mB41, u31] at c41
  rw [mB42, u32] at c42
  exact L4
    (y0 / 10 ^ (d - 4) % 10) (y0 / 1000 % 10) (y1 / 10 ^ (d - 4) % 10) (y1 / 1000 % 10)
    (y2 / 10 ^ (d - 4) % 10) (y2 / 1000 % 10)
    (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0)
    (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0)
    (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0)
    (if 10 ^ (d - 4) ≤ y0 % 10 ^ (d - 4) + y1 % 10 ^ (d - 4) then 1 else 0)
    (if 10 ^ (d - 4) ≤ R1 % 10 ^ (d - 4) + y2 % 10 ^ (d - 4) then 1 else 0)
    (if 10 ^ (d - 4) ≤ R2 % 10 ^ (d - 4) + y0 % 10 ^ (d - 4) then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _) (cble _) (cble _) (cble _) (cble _) (cble _)
    c310 c311 c312 c40 c41 c42


-- tiny subtractions for mirror exponents and bounds
lemma ss11 {d : ℕ} (h : 4 ≤ d) : d - 1 - 1 = d - 2 := by omega
lemma ss12 {d : ℕ} (h : 4 ≤ d) : d - 1 - 2 = d - 3 := by omega
lemma ss13 {d : ℕ} (h : 4 ≤ d) : d - 1 - 3 = d - 4 := by omega
lemma sb1 {d : ℕ} (h : 4 ≤ d) : d - 1 - (d - 2) = 1 := by omega
lemma sb2 {d : ℕ} (h : 4 ≤ d) : d - 1 - (d - 3) = 2 := by omega
lemma sb3 {d : ℕ} (h : 4 ≤ d) : d - 1 - (d - 4) = 3 := by omega
lemma lj1 {d : ℕ} (h : 4 ≤ d) : d - 1 < d := by omega
lemma lj2 {d : ℕ} (h : 4 ≤ d) : d - 2 < d := by omega
lemma lj3 {d : ℕ} (h : 4 ≤ d) : d - 3 < d := by omega
lemma lj4 {d : ℕ} (h : 4 ≤ d) : d - 4 < d := by omega
lemma lj5 {d : ℕ} (h : 4 ≤ d) : (1 : ℕ) < d := by omega
lemma lj6 {d : ℕ} (h : 4 ≤ d) : (2 : ℕ) < d := by omega
lemma lj7 {d : ℕ} (h : 4 ≤ d) : (3 : ℕ) < d := by omega

-- mirror: digit j of rev x = digit (numd x - 1 - j) of x
lemma mir {x d j : ℕ} (hnum : numd x = d) (hz : x % 10 ≠ 0) (hj : j < d) :
    rev x / 10 ^ j % 10 = x / 10 ^ (d - 1 - j) % 10 := by
  have e := rev_dgt x hz j (by rwa [hnum])
  unfold dgt at e
  rwa [hnum] at e

-- outer level-0 linear system, orbit-C signs (+,-,-)
lemma L0 (h0 l0 h1 l1 h2 l2 D0 D1 D2 : ℕ)
    (bD0 : 1 ≤ D0) (bD0' : D0 ≤ 8) (bD1 : 1 ≤ D1) (bD1' : D1 ≤ 8)
    (bD2 : 1 ≤ D2) (bD2' : D2 ≤ 8)
    (bh0 : 1 ≤ h0) (bh0' : h0 ≤ 9) (bh1 : 1 ≤ h1) (bh1' : h1 ≤ 9)
    (bh2 : 1 ≤ h2) (bh2' : h2 ≤ 9)
    (od0 : l0 = h0 + D0) (od1 : h1 = l1 + D1) (od2 : h2 = l2 + D2)
    (lD0 : l1 + D0 = 10) (lD1 : l2 + D1 = 10) (lD2 : l0 + D2 = 10)
    (hD0 : h1 + 1 = D0 ∨ h1 = D0) (hD1 : h2 + 1 = D1 ∨ h2 = D1)
    (hD2 : h0 + 1 = D2 ∨ h0 = D2)
    : h0 = 1 ∧ l0 = 9 ∧ h1 = 8 ∧ l1 = 2 ∧ h2 = 5 ∧ l2 = 4 := by
  rcases hD0 with h | h <;> rcases hD1 with h1 | h1 <;> rcases hD2 with h2 | h2 <;>
    omega

-- full orbit-C wiring: 3-cycle, sign pattern (+,-,-), all numd = d >= 8
lemma kill_orbitC (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d)
    (hd : 8 ≤ d)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10 ^ (d - 1) < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10 ^ (d - 1))
    (hS2 : y2 % 10 < y2 / 10 ^ (d - 1)) : False := by
  have h4 : (4:ℕ) ≤ d := le_trans (show (4:ℕ) ≤ 8 by norm_num) hd
  -- os packs
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20] at od2 lD2 hD2 a2p a2m
  -- sigma-disjunct selection
  have ed0 : y0 % 10 = y0 / 10 ^ (d - 1) + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10 ^ (d - 1) = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 10 ^ (d - 1) = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  -- add-form relations
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  -- digit bounds
  have bh0 : 1 ≤ y0 / 10 ^ (d - 1) := by rw [← hn0]; exact lead_pos y0 hy0
  have bh0' : y0 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y0 hy0
    rw [hn0] at this; omega
  have bh1 : 1 ≤ y1 / 10 ^ (d - 1) := by rw [← hn1]; exact lead_pos y1 hy1
  have bh1' : y1 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y1 hy1
    rw [hn1] at this; omega
  have bh2 : 1 ≤ y2 / 10 ^ (d - 1) := by rw [← hn2]; exact lead_pos y2 hy2
  have bh2' : y2 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y2 hy2
    rw [hn2] at this; omega
  -- outer system solve
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := L0
    (y0 / 10 ^ (d - 1)) (y0 % 10) (y1 / 10 ^ (d - 1)) (y1 % 10)
    (y2 / 10 ^ (d - 1)) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  -- mirrors
  have mA10 : rev y0 % 10 = y0 / 10 ^ (d - 1) := by
    rw [← hn0]; exact rev_mod y0 hy0
  have mA11 : rev y1 % 10 = y1 / 10 ^ (d - 1) := by
    rw [← hn1]; exact rev_mod y1 hy1
  have mA12 : rev y2 % 10 = y2 / 10 ^ (d - 1) := by
    rw [← hn2]; exact rev_mod y2 hy2
  have s11 := ss11 h4
  have s12v := ss12 h4
  have s13v := ss13 h4
  have t1 := sb1 h4
  have t2 := sb2 h4
  have t3 := sb3 h4
  have mA20 : rev y0 / 10 % 10 = y0 / 10 ^ (d - 2) % 10 := by
    have e := mir hn0 hz0 (lj5 h4); rwa [s11] at e
  have mA21 : rev y1 / 10 % 10 = y1 / 10 ^ (d - 2) % 10 := by
    have e := mir hn1 hz1 (lj5 h4); rwa [s11] at e
  have mA22 : rev y2 / 10 % 10 = y2 / 10 ^ (d - 2) % 10 := by
    have e := mir hn2 hz2 (lj5 h4); rwa [s11] at e
  have mA30 : rev y0 / 100 % 10 = y0 / 10 ^ (d - 3) % 10 := by
    have e := mir hn0 hz0 (lj6 h4); rwa [s12v] at e
  have mA31 : rev y1 / 100 % 10 = y1 / 10 ^ (d - 3) % 10 := by
    have e := mir hn1 hz1 (lj6 h4); rwa [s12v] at e
  have mA32 : rev y2 / 100 % 10 = y2 / 10 ^ (d - 3) % 10 := by
    have e := mir hn2 hz2 (lj6 h4); rwa [s12v] at e
  have mA40 : rev y0 / 1000 % 10 = y0 / 10 ^ (d - 4) % 10 := by
    have e := mir hn0 hz0 (lj7 h4); rwa [s13v] at e
  have mA41 : rev y1 / 1000 % 10 = y1 / 10 ^ (d - 4) % 10 := by
    have e := mir hn1 hz1 (lj7 h4); rwa [s13v] at e
  have mA42 : rev y2 / 1000 % 10 = y2 / 10 ^ (d - 4) % 10 := by
    have e := mir hn2 hz2 (lj7 h4); rwa [s13v] at e
  have mB10 : rev y0 / 10 ^ (d - 1) % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have mB11 : rev y1 / 10 ^ (d - 1) % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have mB12 : rev y2 / 10 ^ (d - 1) % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have mB20 : rev y0 / 10 ^ (d - 2) % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (lj2 h4); rwa [t1, pow_one] at e
  have mB21 : rev y1 / 10 ^ (d - 2) % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (lj2 h4); rwa [t1, pow_one] at e
  have mB22 : rev y2 / 10 ^ (d - 2) % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (lj2 h4); rwa [t1, pow_one] at e
  have mB30 : rev y0 / 10 ^ (d - 3) % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (lj3 h4); rwa [t2] at e
  have mB31 : rev y1 / 10 ^ (d - 3) % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (lj3 h4); rwa [t2] at e
  have mB32 : rev y2 / 10 ^ (d - 3) % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (lj3 h4); rwa [t2] at e
  have mB40 : rev y0 / 10 ^ (d - 4) % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (lj4 h4); rwa [t3] at e
  have mB41 : rev y1 / 10 ^ (d - 4) % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (lj4 h4); rwa [t3] at e
  have mB42 : rev y2 / 10 ^ (d - 4) % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (lj4 h4); rwa [t3] at e
  exact coreC y0 y1 y2 (rev y0) (rev y1) (rev y2) d hd
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    mA10 mA11 mA12 mA20 mA21 mA22 mA30 mA31 mA32 mA40 mA41 mA42
    mB10 mB11 mB12 mB20 mB21 mB22 mB30 mB31 mB32 mB40 mB41 mB42

-- orbit-A: sigma pattern (+,-,+), level-2 unsat systems
lemma LA2f1 (p0 q0 p1 q1 p2 q2 c02 c12 c22 g02 g12 g22 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9) (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc02 : c02 ≤ 1) (bc12 : c12 ≤ 1) (bc22 : c22 ≤ 1)
    (bg02 : g02 ≤ 1) (bg12 : g12 ≤ 1) (bg22 : g22 ≤ 1)
    (E01 : p0 + 10 * c02 = q0 + q1 + 1)
    (E11 : q1 + 10 * c12 = p1 + q2 + 1)
    (E21 : p2 + 10 * c22 = q2 + q0 + 1)
    (F01 : q0 = p0 + p1 + g02)
    (F11 : p1 = q1 + p2 + g12)
    (F21 : q2 + 10 = p2 + p0 + g22)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc02 with h | h <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc12 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc22 with h2 | h2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg02 with h3 | h3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg12 with h4 | h4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg22 with h5 | h5 <;>
  subst h h1 h2 h3 h4 h5 <;> omega

lemma LA2f2 (p0 q0 p1 q1 p2 q2 c02 c12 c22 g02 g12 g22 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9) (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc02 : c02 ≤ 1) (bc12 : c12 ≤ 1) (bc22 : c22 ≤ 1)
    (bg02 : g02 ≤ 1) (bg12 : g12 ≤ 1) (bg22 : g22 ≤ 1)
    (E01 : p0 + 10 * c02 = q0 + q1 + 1)
    (E11 : q1 + 10 * c12 = p1 + q2 + 1)
    (E21 : p2 + 10 * c22 = q2 + q0 + 1)
    (F01 : q0 + 10 = p0 + p1 + g02)
    (F11 : p1 + 10 = q1 + p2 + g12)
    (F21 : q2 = p2 + p0 + g22)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc02 with h | h <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc12 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc22 with h2 | h2 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg02 with h3 | h3 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg12 with h4 | h4 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bg22 with h5 | h5 <;>
  subst h h1 h2 h3 h4 h5 <;> omega

lemma coreA1 (y0 y1 y2 R0 R1 R2 d : ℕ)
    (hd : 8 ≤ d)
    (o0 : y0 / 10 ^ (d - 1) = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 10 ^ (d - 1) = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 10 ^ (d - 1) = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (mA10 : R0 % 10 = y0 / 10 ^ (d - 1))
    (mA11 : R1 % 10 = y1 / 10 ^ (d - 1))
    (mA12 : R2 % 10 = y2 / 10 ^ (d - 1))
    (mA20 : R0 / 10 % 10 = y0 / 10 ^ (d - 2) % 10)
    (mA21 : R1 / 10 % 10 = y1 / 10 ^ (d - 2) % 10)
    (mA22 : R2 / 10 % 10 = y2 / 10 ^ (d - 2) % 10)
    (mB10 : R0 / 10 ^ (d - 1) % 10 = y0 % 10)
    (mB11 : R1 / 10 ^ (d - 1) % 10 = y1 % 10)
    (mB12 : R2 / 10 ^ (d - 1) % 10 = y2 % 10)
    (mB20 : R0 / 10 ^ (d - 2) % 10 = y0 / 10 % 10)
    (mB21 : R1 / 10 ^ (d - 2) % 10 = y1 / 10 % 10)
    (mB22 : R2 / 10 ^ (d - 2) % 10 = y2 / 10 % 10)
    : False := by
  have h4 : (4:ℕ) ≤ d := le_trans (show (4:ℕ) ≤ 8 by norm_num) hd
  have hPM1 := pm1 h4
  have hPM2 := pm2 h4
  have hP1 : 0 < 10 ^ (d - 1) := by positivity
  have hP2 : 0 < 10 ^ (d - 2) := by positivity
  have v10 : (if (10:ℕ) ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v11 : (if (10:ℕ) ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := mA11
    have e2 := o2
    have e3 := o5
    clear * - e1 e2 e3
    exact if_pos (by omega)
  have v12 : (if (10:ℕ) ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10 ^ (d - 1) % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 ^ (d - 1) < 10), o0]
  have hh1 : y1 / 10 ^ (d - 1) % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 ^ (d - 1) < 10), o2]
  have hh2 : y2 / 10 ^ (d - 1) % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 ^ (d - 1) < 10), o4]
  have c10 := col_add R0 y0 y1 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e0
  have c11 := col_add y1 R1 y2 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e1
  have c12 := col_add R2 y2 y0 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e2
  rw [mB10, o1, hh0, hh1] at c10
  rw [hh1, mB11, o3, hh2] at c11
  rw [mB12, o5, hh2, hh0] at c12
  have ig10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig12 : (if 10 ^ (d - 1) ≤ y2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have g10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) = 0 := by
    have e1 := c10
    have e2 := ig10
    clear * - e1 e2
    omega
  have g11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) = 0 := by
    have e1 := c11
    have e2 := ig11
    clear * - e1 e2
    omega
  have g12 : (if 10 ^ (d - 1) ≤ y2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) = 1 := by
    have e1 := c12
    have e2 := ig12
    clear * - e1 e2
    omega
  have c110 := col_add R0 y0 y1 10 100 rfl (by norm_num) e0
  have c111 := col_add y1 R1 y2 10 100 rfl (by norm_num) e1
  have c112 := col_add R2 y2 y0 10 100 rfl (by norm_num) e2
  rw [mA20, v10] at c110
  rw [mA21, v11] at c111
  rw [mA22, v12] at c112
  have c20 := col_add R0 y0 y1 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e0
  have c21 := col_add y1 R1 y2 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e1
  have c22 := col_add R2 y2 y0 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e2
  rw [mB20, g10] at c20
  rw [mB21, g11] at c21
  rw [mB22, g12] at c22
  exact LA2f1
    (y0 / 10 ^ (d - 2) % 10) (y0 / 10 % 10) (y1 / 10 ^ (d - 2) % 10) (y1 / 10 % 10)
    (y2 / 10 ^ (d - 2) % 10) (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 10 ^ (d - 2) ≤ y0 % 10 ^ (d - 2) + y1 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ R1 % 10 ^ (d - 2) + y2 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ y2 % 10 ^ (d - 2) + y0 % 10 ^ (d - 2) then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _) (cble _) (cble _) (cble _) (cble _) (cble _)
    c110 c111 c112 c20 c21 c22

lemma coreA2 (y0 y1 y2 R0 R1 R2 d : ℕ)
    (hd : 8 ≤ d)
    (o0 : y0 / 10 ^ (d - 1) = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10 ^ (d - 1) = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10 ^ (d - 1) = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (mA10 : R0 % 10 = y0 / 10 ^ (d - 1))
    (mA11 : R1 % 10 = y1 / 10 ^ (d - 1))
    (mA12 : R2 % 10 = y2 / 10 ^ (d - 1))
    (mA20 : R0 / 10 % 10 = y0 / 10 ^ (d - 2) % 10)
    (mA21 : R1 / 10 % 10 = y1 / 10 ^ (d - 2) % 10)
    (mA22 : R2 / 10 % 10 = y2 / 10 ^ (d - 2) % 10)
    (mB10 : R0 / 10 ^ (d - 1) % 10 = y0 % 10)
    (mB11 : R1 / 10 ^ (d - 1) % 10 = y1 % 10)
    (mB12 : R2 / 10 ^ (d - 1) % 10 = y2 % 10)
    (mB20 : R0 / 10 ^ (d - 2) % 10 = y0 / 10 % 10)
    (mB21 : R1 / 10 ^ (d - 2) % 10 = y1 / 10 % 10)
    (mB22 : R2 / 10 ^ (d - 2) % 10 = y2 / 10 % 10)
    : False := by
  have h4 : (4:ℕ) ≤ d := le_trans (show (4:ℕ) ≤ 8 by norm_num) hd
  have hPM1 := pm1 h4
  have hPM2 := pm2 h4
  have hP1 : 0 < 10 ^ (d - 1) := by positivity
  have hP2 : 0 < 10 ^ (d - 2) := by positivity
  have v10 : (if (10:ℕ) ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v11 : (if (10:ℕ) ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := mA11
    have e2 := o2
    have e3 := o5
    clear * - e1 e2 e3
    exact if_pos (by omega)
  have v12 : (if (10:ℕ) ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10 ^ (d - 1) % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 ^ (d - 1) < 10), o0]
  have hh1 : y1 / 10 ^ (d - 1) % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 ^ (d - 1) < 10), o2]
  have hh2 : y2 / 10 ^ (d - 1) % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 ^ (d - 1) < 10), o4]
  have c10 := col_add R0 y0 y1 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e0
  have c11 := col_add y1 R1 y2 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e1
  have c12 := col_add R2 y2 y0 (10 ^ (d - 1)) (10 ^ d) hPM1 hP1 e2
  rw [mB10, o1, hh0, hh1] at c10
  rw [hh1, mB11, o3, hh2] at c11
  rw [mB12, o5, hh2, hh0] at c12
  have ig10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have ig12 : (if 10 ^ (d - 1) ≤ y2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) ≤ 1 := cble _
  have g10 : (if 10 ^ (d - 1) ≤ y0 % 10 ^ (d - 1) + y1 % 10 ^ (d - 1) then 1 else 0) = 1 := by
    have e1 := c10
    have e2 := ig10
    clear * - e1 e2
    omega
  have g11 : (if 10 ^ (d - 1) ≤ R1 % 10 ^ (d - 1) + y2 % 10 ^ (d - 1) then 1 else 0) = 1 := by
    have e1 := c11
    have e2 := ig11
    clear * - e1 e2
    omega
  have g12 : (if 10 ^ (d - 1) ≤ y2 % 10 ^ (d - 1) + y0 % 10 ^ (d - 1) then 1 else 0) = 0 := by
    have e1 := c12
    have e2 := ig12
    clear * - e1 e2
    omega
  have c110 := col_add R0 y0 y1 10 100 rfl (by norm_num) e0
  have c111 := col_add y1 R1 y2 10 100 rfl (by norm_num) e1
  have c112 := col_add R2 y2 y0 10 100 rfl (by norm_num) e2
  rw [mA20, v10] at c110
  rw [mA21, v11] at c111
  rw [mA22, v12] at c112
  have c20 := col_add R0 y0 y1 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e0
  have c21 := col_add y1 R1 y2 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e1
  have c22 := col_add R2 y2 y0 (10 ^ (d - 2)) (10 ^ (d - 1)) hPM2 hP2 e2
  rw [mB20, g10] at c20
  rw [mB21, g11] at c21
  rw [mB22, g12] at c22
  exact LA2f2
    (y0 / 10 ^ (d - 2) % 10) (y0 / 10 % 10) (y1 / 10 ^ (d - 2) % 10) (y1 / 10 % 10)
    (y2 / 10 ^ (d - 2) % 10) (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 10 ^ (d - 2) ≤ y0 % 10 ^ (d - 2) + y1 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ R1 % 10 ^ (d - 2) + y2 % 10 ^ (d - 2) then 1 else 0)
    (if 10 ^ (d - 2) ≤ y2 % 10 ^ (d - 2) + y0 % 10 ^ (d - 2) then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _) (cble _) (cble _) (cble _) (cble _) (cble _)
    c110 c111 c112 c20 c21 c22

-- outer level-0 system, orbit-A signs (+,-,+): two solutions
lemma L0A (h0 l0 h1 l1 h2 l2 D0 D1 D2 : ℕ)
    (bD0 : 1 ≤ D0) (bD0' : D0 ≤ 8) (bD1 : 1 ≤ D1) (bD1' : D1 ≤ 8)
    (bD2 : 1 ≤ D2) (bD2' : D2 ≤ 8)
    (bh0 : 1 ≤ h0) (bh0' : h0 ≤ 9) (bh1 : 1 ≤ h1) (bh1' : h1 ≤ 9)
    (bh2 : 1 ≤ h2) (bh2' : h2 ≤ 9)
    (od0 : l0 = h0 + D0) (od1 : h1 = l1 + D1) (od2 : l2 = h2 + D2)
    (lD0 : l1 + D0 = 10) (lD1 : l2 + D1 = 10) (lD2 : l0 + D2 = 10)
    (hD0 : h1 + 1 = D0 ∨ h1 = D0) (hD1 : h2 + 1 = D1 ∨ h2 = D1)
    (hD2 : h0 + 1 = D2 ∨ h0 = D2)
    : (h0 = 1 ∧ l0 = 8 ∧ h1 = 7 ∧ l1 = 3 ∧ h2 = 4 ∧ l2 = 6) ∨
      (h0 = 1 ∧ l0 = 9 ∧ h1 = 7 ∧ l1 = 2 ∧ h2 = 4 ∧ l2 = 5) := by
  rcases hD0 with h | h <;> rcases hD1 with h1 | h1 <;> rcases hD2 with h2 | h2 <;>
    omega

lemma kill_orbitA (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d)
    (hd : 8 ≤ d)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10 ^ (d - 1) < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10 ^ (d - 1))
    (hS2 : y2 / 10 ^ (d - 1) < y2 % 10) : False := by
  have h4 : (4:ℕ) ≤ d := le_trans (show (4:ℕ) ≤ 8 by norm_num) hd
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 10 ^ (d - 1) + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10 ^ (d - 1) = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 10 ^ (d - 1) + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 10 ^ (d - 1) := by rw [← hn0]; exact lead_pos y0 hy0
  have bh0' : y0 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y0 hy0
    rw [hn0] at this; omega
  have bh1 : 1 ≤ y1 / 10 ^ (d - 1) := by rw [← hn1]; exact lead_pos y1 hy1
  have bh1' : y1 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y1 hy1
    rw [hn1] at this; omega
  have bh2 : 1 ≤ y2 / 10 ^ (d - 1) := by rw [← hn2]; exact lead_pos y2 hy2
  have bh2' : y2 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y2 hy2
    rw [hn2] at this; omega
  have s11 := ss11 h4
  have mA10 : rev y0 % 10 = y0 / 10 ^ (d - 1) := by
    rw [← hn0]; exact rev_mod y0 hy0
  have mA11 : rev y1 % 10 = y1 / 10 ^ (d - 1) := by
    rw [← hn1]; exact rev_mod y1 hy1
  have mA12 : rev y2 % 10 = y2 / 10 ^ (d - 1) := by
    rw [← hn2]; exact rev_mod y2 hy2
  have mA20 : rev y0 / 10 % 10 = y0 / 10 ^ (d - 2) % 10 := by
    have e := mir hn0 hz0 (lj5 h4); rwa [s11] at e
  have mA21 : rev y1 / 10 % 10 = y1 / 10 ^ (d - 2) % 10 := by
    have e := mir hn1 hz1 (lj5 h4); rwa [s11] at e
  have mA22 : rev y2 / 10 % 10 = y2 / 10 ^ (d - 2) % 10 := by
    have e := mir hn2 hz2 (lj5 h4); rwa [s11] at e
  have mB10 : rev y0 / 10 ^ (d - 1) % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have mB11 : rev y1 / 10 ^ (d - 1) % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have mB12 : rev y2 / 10 ^ (d - 1) % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (lj1 h4)
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at e
  have t1 := sb1 h4
  have mB20 : rev y0 / 10 ^ (d - 2) % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (lj2 h4); rwa [t1, pow_one] at e
  have mB21 : rev y1 / 10 ^ (d - 2) % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (lj2 h4); rwa [t1, pow_one] at e
  have mB22 : rev y2 / 10 ^ (d - 2) % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (lj2 h4); rwa [t1, pow_one] at e
  have hL0 := L0A
    (y0 / 10 ^ (d - 1)) (y0 % 10) (y1 / 10 ^ (d - 1)) (y1 % 10)
    (y2 / 10 ^ (d - 1)) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreA1 y0 y1 y2 (rev y0) (rev y1) (rev y2) d hd
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      mA10 mA11 mA12 mA20 mA21 mA22
      mB10 mB11 mB12 mB20 mB21 mB22
  · exact coreA2 y0 y1 y2 (rev y0) (rev y1) (rev y2) d hd
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      mA10 mA11 mA12 mA20 mA21 mA22
      mB10 mB11 mB12 mB20 mB21 mB22

-- instant kills: all-plus and all-minus sigma patterns have no outer solution
lemma L0pp (h0 l0 h1 l1 h2 l2 D0 D1 D2 : ℕ)
    (bD0 : 1 ≤ D0) (bD0' : D0 ≤ 8) (bD1 : 1 ≤ D1) (bD1' : D1 ≤ 8)
    (bD2 : 1 ≤ D2) (bD2' : D2 ≤ 8)
    (bh0 : 1 ≤ h0) (bh0' : h0 ≤ 9) (bh1 : 1 ≤ h1) (bh1' : h1 ≤ 9)
    (bh2 : 1 ≤ h2) (bh2' : h2 ≤ 9)
    (od0 : l0 = h0 + D0) (od1 : l1 = h1 + D1) (od2 : l2 = h2 + D2)
    (lD0 : l1 + D0 = 10) (lD1 : l2 + D1 = 10) (lD2 : l0 + D2 = 10)
    (hD0 : h1 + 1 = D0 ∨ h1 = D0) (hD1 : h2 + 1 = D1 ∨ h2 = D1)
    (hD2 : h0 + 1 = D2 ∨ h0 = D2)
    : False := by
  rcases hD0 with h | h <;> rcases hD1 with h1 | h1 <;> rcases hD2 with h2 | h2 <;>
    omega

lemma L0mm (h0 l0 h1 l1 h2 l2 D0 D1 D2 : ℕ)
    (bD0 : 1 ≤ D0) (bD0' : D0 ≤ 8) (bD1 : 1 ≤ D1) (bD1' : D1 ≤ 8)
    (bD2 : 1 ≤ D2) (bD2' : D2 ≤ 8)
    (bh0 : 1 ≤ h0) (bh0' : h0 ≤ 9) (bh1 : 1 ≤ h1) (bh1' : h1 ≤ 9)
    (bh2 : 1 ≤ h2) (bh2' : h2 ≤ 9)
    (od0 : h0 = l0 + D0) (od1 : h1 = l1 + D1) (od2 : h2 = l2 + D2)
    (lD0 : l1 + D0 = 10) (lD1 : l2 + D1 = 10) (lD2 : l0 + D2 = 10)
    (hD0 : h1 + 1 = D0 ∨ h1 = D0) (hD1 : h2 + 1 = D1 ∨ h2 = D1)
    (hD2 : h0 + 1 = D2 ∨ h0 = D2)
    : False := by
  rcases hD0 with h | h <;> rcases hD1 with h1 | h1 <;> rcases hD2 with h2 | h2 <;>
    omega

-- 8-sigma dispatcher (27 trichotomy leaves)
lemma kill8 (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d)
    (hd : 8 ≤ d)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20] at od2 lD2 hD2 a2p a2m
  have bh0 : 1 ≤ y0 / 10 ^ (d - 1) := by rw [← hn0]; exact lead_pos y0 hy0
  have bh0' : y0 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y0 hy0
    rw [hn0] at this; omega
  have bh1 : 1 ≤ y1 / 10 ^ (d - 1) := by rw [← hn1]; exact lead_pos y1 hy1
  have bh1' : y1 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y1 hy1
    rw [hn1] at this; omega
  have bh2 : 1 ≤ y2 / 10 ^ (d - 1) := by rw [← hn2]; exact lead_pos y2 hy2
  have bh2' : y2 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y2 hy2
    rw [hn2] at this; omega
  rcases lt_trichotomy (y0 / 10 ^ (d - 1)) (y0 % 10) with s0 | s0 | s0 <;>
  rcases lt_trichotomy (y1 / 10 ^ (d - 1)) (y1 % 10) with s1 | s1 | s1 <;>
  rcases lt_trichotomy (y2 / 10 ^ (d - 1)) (y2 % 10) with s2 | s2 | s2
  · -- +++
    have ed0 : y0 % 10 = y0 / 10 ^ (d - 1) + D0 := by
      rcases od0 with h | h
      · exfalso
        have e1 := hD0lo
        have e2 := s0
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    have ed1 : y1 % 10 = y1 / 10 ^ (d - 1) + D1 := by
      rcases od1 with h | h
      · exfalso
        have e1 := hD1lo
        have e2 := s1
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    have ed2 : y2 % 10 = y2 / 10 ^ (d - 1) + D2 := by
      rcases od2 with h | h
      · exfalso
        have e1 := hD2lo
        have e2 := s2
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    exact L0pp _ _ _ _ _ _ D0 D1 D2
      hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
      bh0 bh0' bh1 bh1' bh2 bh2'
      ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  · -- ++=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ++- -> rotate to +-+ on (y1,y2,y0)
    exact kill_orbitA y1 y2 y0 d hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hd hz1 hz2 hz0 s1 s2 s0
  · -- +=<
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- += =  (s1 : h1 = l1)
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +=>
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-+ direct
    exact kill_orbitA y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hd hz0 hz1 hz2 s0 s1 s2
  · -- +-=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-- direct
    exact kill_orbitC y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hd hz0 hz1 hz2 s0 s1 s2
  · -- =<<
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =<=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =<>
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ==<
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ===
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ==>
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =><
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =>=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =>>
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -++ -> rotate to +-+ on (y2,y0,y1)
    exact kill_orbitA y2 y0 y1 d hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hd hz2 hz0 hz1 s2 s0 s1
  · -- -+=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -+- -> rotate to +-- on (y1,y2,y0)
    exact kill_orbitC y1 y2 y0 d hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hd hz1 hz2 hz0 s1 s2 s0
  · -- -=<
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -= =
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -=>
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -->+ -> rotate to +-- on (y2,y0,y1)
    exact kill_orbitC y2 y0 y1 d hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hd hz2 hz0 hz1 s2 s0 s1
  · -- ->=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ---
    have ed0 : y0 / 10 ^ (d - 1) = y0 % 10 + D0 := by
      rcases od0 with h | h
      · exact h
      · exfalso
        have e1 := hD0lo
        have e2 := s0
        have e3 := h
        clear * - e1 e2 e3
        omega
    have ed1 : y1 / 10 ^ (d - 1) = y1 % 10 + D1 := by
      rcases od1 with h | h
      · exact h
      · exfalso
        have e1 := hD1lo
        have e2 := s1
        have e3 := h
        clear * - e1 e2 e3
        omega
    have ed2 : y2 / 10 ^ (d - 1) = y2 % 10 + D2 := by
      rcases od2 with h | h
      · exact h
      · exfalso
        have e1 := hD2lo
        have e2 := s2
        have e3 := h
        clear * - e1 e2 e3
        omega
    exact L0mm _ _ _ _ _ _ D0 D1 D2
      hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
      bh0 bh0' bh1 bh1' bh2 bh2'
      ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
-- trailing-zero kill: if a cycle element ends in 0, its predecessor's
-- column-0 equation forces l_pred = h_pred, contradicted by os
lemma hzk (x y : ℕ) (hxy : step x = y) (hd : numd y = numd x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : y % 10 = 0) : False := by
  have edisj : x + step x = rev x ∨ rev x + step x = x := by
    have e : step x = x - rev x + (rev x - x) := rfl
    omega
  rw [hxy] at edisj
  have bl : x % 10 ≤ 9 := Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))
  rcases edisj with e | e
  · -- rev x = x + y
    have z0 : (if (1:ℕ) ≤ x % 1 + y % 1 then 1 else 0) = 0 := if_neg (by omega)
    have c := col_add (rev x) x y 1 10 rfl (by norm_num) e.symm
    simp only [Nat.div_one, hz, z0] at c
    rw [rev_mod x hx] at c
    have bv : (if (10:ℕ) ≤ x % 10 + (0:ℕ) then 1 else 0) ≤ 1 := cble _
    have lhx : x % 10 = x / 10 ^ (numd x - 1) := by
      have e1 := c
      have e2 := bv
      have e3 := lead_pos x hx
      have e4 := lead_lt10 x hx
      have e5 := bl
      clear * - e1 e2 e3 e4 e5
      omega
    have hzx : x % 10 ≠ 0 := by
      have e1 := lhx
      have e2 := lead_pos x hx
      clear * - e1 e2
      omega
    obtain ⟨Dx, lo, hi, odx, lDx, hDx, apx, amx⟩ :=
      os x hx (by rw [hxy]; exact hy) (by rw [hxy, hd]) hzx
    rcases odx with h | h <;>
      · have e1 := lo
        have e2 := lhx
        have e3 := h
        clear * - e1 e2 e3
        omega
  · -- x = rev x + y
    have z0 : (if (1:ℕ) ≤ rev x % 1 + y % 1 then 1 else 0) = 0 := if_neg (by omega)
    have c := col_add x (rev x) y 1 10 rfl (by norm_num) e.symm
    simp only [Nat.div_one, hz, z0] at c
    rw [rev_mod x hx] at c
    have bv : (if (10:ℕ) ≤ x / 10 ^ (numd x - 1) + (0:ℕ) then 1 else 0) ≤ 1 := cble _
    have lhx : x % 10 = x / 10 ^ (numd x - 1) := by
      have e1 := c
      have e2 := bv
      have e3 := lead_pos x hx
      have e4 := lead_lt10 x hx
      have e5 := bl
      clear * - e1 e2 e3 e4 e5
      omega
    have hzx : x % 10 ≠ 0 := by
      have e1 := lhx
      have e2 := lead_pos x hx
      clear * - e1 e2
      omega
    obtain ⟨Dx, lo, hi, odx, lDx, hDx, apx, amx⟩ :=
      os x hx (by rw [hxy]; exact hy) (by rw [hxy, hd]) hzx
    rcases odx with h | h <;>
      · have e1 := lo
        have e2 := lhx
        have e3 := h
        clear * - e1 e2 e3
        omega

-- wrapper: derive the three hz's via hzk on predecessors, then kill8
lemma kill8w (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d)
    (hd : 8 ≤ d) : False := by
  have hz0 : y0 % 10 ≠ 0 := fun h =>
    hzk y2 y0 s20 (hn0.trans hn2.symm) hy2 hy0 h
  have hz1 : y1 % 10 ≠ 0 := fun h =>
    hzk y0 y1 s01 (hn1.trans hn0.symm) hy0 hy1 h
  have hz2 : y2 % 10 ≠ 0 := fun h =>
    hzk y1 y2 s12 (hn2.trans hn1.symm) hy1 hy2 h
  exact kill8 y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hd hz0 hz1 hz2
lemma LT2C (i0 i1 i2 : ℕ)
    (E0 : 9 + 10 * i0 = 1 + 8 + 1)
    (E1 : 8 + 10 * i1 = 2 + 5 + 1)
    (E2 : 5 + 10 * i2 = 4 + 1 + 1)
    : False := by
  omega

lemma LT2A1 (i0 i1 i2 : ℕ)
    (E0 : 8 + 10 * i0 = 1 + 7 + 1)
    (E1 : 7 + 10 * i1 = 3 + 4 + 1)
    (E2 : 6 + 10 * i2 = 4 + 1 + 1)
    : False := by
  omega

lemma LT2A2 (i0 i1 i2 : ℕ)
    (E0 : 9 + 10 * i0 = 1 + 7 + 1)
    (E1 : 7 + 10 * i1 = 2 + 4 + 1)
    (E2 : 5 + 10 * i2 = 4 + 1 + 1)
    : False := by
  omega

lemma LM3C (q0 q1 q2 : ℕ)
    (E0 : q0 + 10 * 0 = q0 + q1 + 1)
    (E1 : q1 + 10 * 1 = q1 + q2 + 1)
    (E2 : q2 + 10 * 0 = q2 + q0 + 1)
    : False := by
  omega

lemma LM3A1 (q0 q1 q2 : ℕ)
    (E0 : q0 + 10 * 0 = q0 + q1 + 1)
    (E1 : q1 + 10 * 0 = q1 + q2 + 1)
    (E2 : q2 + 10 * 1 = q2 + q0 + 1)
    : False := by
  omega

lemma LM3A2 (q0 q1 q2 : ℕ)
    (E0 : q0 + 10 * 1 = q0 + q1 + 1)
    (E1 : q1 + 10 * 1 = q1 + q2 + 1)
    (E2 : q2 + 10 * 0 = q2 + q0 + 1)
    : False := by
  omega

lemma LA4C (p0 q0 p1 q1 p2 q2 c0 c1 c2 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9)
    (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc0 : c0 ≤ 1)
    (bc1 : c1 ≤ 1)
    (bc2 : c2 ≤ 1)
    (E0 : p0 + 10 * c0 = q0 + q1 + 1)
    (E1 : q1 + 10 * c1 = p1 + q2 + 1)
    (E2 : q2 + 10 * c2 = p2 + q0 + 1)
    (E3 : q0 + 10 * 0 = p0 + p1 + c0)
    (E4 : p1 + 10 * 1 = q1 + p2 + c1)
    (E5 : p2 + 10 * 0 = q2 + p0 + c2)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc0 with h0 | h0 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc1 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc2 with h2 | h2 <;>
  subst h0 h1 h2 <;> omega

lemma LA4A1 (p0 q0 p1 q1 p2 q2 c0 c1 c2 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9)
    (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc0 : c0 ≤ 1)
    (bc1 : c1 ≤ 1)
    (bc2 : c2 ≤ 1)
    (E0 : p0 + 10 * c0 = q0 + q1 + 1)
    (E1 : q1 + 10 * c1 = p1 + q2 + 1)
    (E2 : p2 + 10 * c2 = q2 + q0 + 1)
    (E3 : q0 + 10 * 0 = p0 + p1 + c0)
    (E4 : p1 + 10 * 0 = q1 + p2 + c1)
    (E5 : q2 + 10 * 1 = p2 + p0 + c2)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc0 with h0 | h0 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc1 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc2 with h2 | h2 <;>
  subst h0 h1 h2 <;> omega

lemma LA4A2 (p0 q0 p1 q1 p2 q2 c0 c1 c2 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9)
    (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc0 : c0 ≤ 1)
    (bc1 : c1 ≤ 1)
    (bc2 : c2 ≤ 1)
    (E0 : p0 + 10 * c0 = q0 + q1 + 1)
    (E1 : q1 + 10 * c1 = p1 + q2 + 1)
    (E2 : p2 + 10 * c2 = q2 + q0 + 1)
    (E3 : q0 + 10 * 1 = p0 + p1 + c0)
    (E4 : p1 + 10 * 1 = q1 + p2 + c1)
    (E5 : q2 + 10 * 0 = p2 + p0 + c2)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc0 with h0 | h0 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc1 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc2 with h2 | h2 <;>
  subst h0 h1 h2 <;> omega

lemma LM5C (q0 q1 q2 : ℕ)
    (E0 : q0 + 10 * 1 = q0 + q1 + 1)
    (E1 : q1 + 10 * 0 = q1 + q2 + 0)
    (E2 : q2 + 10 * 0 = q2 + q0 + 1)
    : False := by
  omega

lemma LA6C (p0 q0 p1 q1 p2 q2 c0 c1 c2 : ℕ)
    (bp0 : p0 ≤ 9) (bq0 : q0 ≤ 9)
    (bp1 : p1 ≤ 9) (bq1 : q1 ≤ 9)
    (bp2 : p2 ≤ 9) (bq2 : q2 ≤ 9)
    (bc0 : c0 ≤ 1)
    (bc1 : c1 ≤ 1)
    (bc2 : c2 ≤ 1)
    (E0 : p0 + 10 * c0 = q0 + q1 + 1)
    (E1 : q1 + 10 * c1 = p1 + q2 + 0)
    (E2 : q2 + 10 * c2 = p2 + q0 + 1)
    (E3 : q0 + 10 * 1 = p0 + p1 + c0)
    (E4 : p1 + 10 * 0 = q1 + p2 + c1)
    (E5 : p2 + 10 * 0 = q2 + p0 + c2)
    : False := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc0 with h0 | h0 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc1 with h1 | h1 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bc2 with h2 | h2 <;>
  subst h0 h1 h2 <;> omega

lemma LM7C (q0 q1 q2 : ℕ)
    (E0 : q0 + 10 * 1 = q0 + q1 + 0)
    (E1 : q1 + 10 * 1 = q1 + q2 + 1)
    (E2 : q2 + 10 * 0 = q2 + q0 + 1)
    : False := by
  omega

lemma coreD2C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 10)
    (m01 : R1 % 10 = y1 / 10)
    (m02 : R2 % 10 = y2 / 10)
    (m10 : R0 / 10 % 10 = y0 % 10)
    (m11 : R1 / 10 % 10 = y1 % 10)
    (m12 : R2 / 10 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 10 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 < 10), o0]
  have hh1 : y1 / 10 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 < 10), o2]
  have hh2 : y2 / 10 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [v0, m10, o1, hh0, hh1] at ct0
  rw [v1, hh1, m11, o3, hh2] at ct1
  rw [v2, hh2, m12, o5, hh0] at ct2
  exact LT2C _ _ _ ct0 ct1 ct2

lemma coreD2A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 10 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 10 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 10)
    (m01 : R1 % 10 = y1 / 10)
    (m02 : R2 % 10 = y2 / 10)
    (m10 : R0 / 10 % 10 = y0 % 10)
    (m11 : R1 / 10 % 10 = y1 % 10)
    (m12 : R2 / 10 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 < 10), o0]
  have hh1 : y1 / 10 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 < 10), o2]
  have hh2 : y2 / 10 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [v0, m10, o1, hh0, hh1] at ct0
  rw [v1, hh1, m11, o3, hh2] at ct1
  rw [v2, m12, o5, hh2, hh0] at ct2
  exact LT2A1 _ _ _ ct0 ct1 ct2

lemma coreD2A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 10)
    (m01 : R1 % 10 = y1 / 10)
    (m02 : R2 % 10 = y2 / 10)
    (m10 : R0 / 10 % 10 = y0 % 10)
    (m11 : R1 / 10 % 10 = y1 % 10)
    (m12 : R2 / 10 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10 < 10), o0]
  have hh1 : y1 / 10 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10 < 10), o2]
  have hh2 : y2 / 10 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [v0, m10, o1, hh0, hh1] at ct0
  rw [v1, hh1, m11, o3, hh2] at ct1
  rw [v2, m12, o5, hh2, hh0] at ct2
  exact LT2A2 _ _ _ ct0 ct1 ct2

lemma coreD3C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 100 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 100 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 100)
    (m01 : R1 % 10 = y1 / 100)
    (m02 : R2 % 10 = y2 / 100)
    (m10 : R0 / 10 % 10 = y0 / 10 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10 % 10)
    (m20 : R0 / 100 % 10 = y0 % 10)
    (m21 : R1 / 100 % 10 = y1 % 10)
    (m22 : R2 / 100 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 100 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100 < 10), o0]
  have hh1 : y1 / 100 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100 < 10), o2]
  have hh2 : y2 / 100 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, o1, hh0, hh1] at ct0
  rw [hh1, m21, o3, hh2] at ct1
  rw [hh2, m22, o5, hh0] at ct2
  have id0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0, g0] at c10
  rw [m11, v1, g1] at c11
  rw [m12, v2, g2] at c12
  exact LM3C (y0 / 10 % 10) (y1 / 10 % 10) (y2 / 10 % 10) c10 c11 c12

lemma coreD3A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 100 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 100 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 100)
    (m01 : R1 % 10 = y1 / 100)
    (m02 : R2 % 10 = y2 / 100)
    (m10 : R0 / 10 % 10 = y0 / 10 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10 % 10)
    (m20 : R0 / 100 % 10 = y0 % 10)
    (m21 : R1 / 100 % 10 = y1 % 10)
    (m22 : R2 / 100 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 100 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100 < 10), o0]
  have hh1 : y1 / 100 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100 < 10), o2]
  have hh2 : y2 / 100 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, o1, hh0, hh1] at ct0
  rw [hh1, m21, o3, hh2] at ct1
  rw [m22, o5, hh2, hh0] at ct2
  have id0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) = 0 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) = 1 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0, g0] at c10
  rw [m11, v1, g1] at c11
  rw [m12, v2, g2] at c12
  exact LM3A1 (y0 / 10 % 10) (y1 / 10 % 10) (y2 / 10 % 10) c10 c11 c12

lemma coreD3A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 100 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 100 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 100)
    (m01 : R1 % 10 = y1 / 100)
    (m02 : R2 % 10 = y2 / 100)
    (m10 : R0 / 10 % 10 = y0 / 10 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10 % 10)
    (m20 : R0 / 100 % 10 = y0 % 10)
    (m21 : R1 / 100 % 10 = y1 % 10)
    (m22 : R2 / 100 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 100 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100 < 10), o0]
  have hh1 : y1 / 100 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100 < 10), o2]
  have hh2 : y2 / 100 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, o1, hh0, hh1] at ct0
  rw [hh1, m21, o3, hh2] at ct1
  rw [m22, o5, hh2, hh0] at ct2
  have id0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) = 1 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0, g0] at c10
  rw [m11, v1, g1] at c11
  rw [m12, v2, g2] at c12
  exact LM3A2 (y0 / 10 % 10) (y1 / 10 % 10) (y2 / 10 % 10) c10 c11 c12

lemma coreD4C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 1000 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 1000 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 1000)
    (m01 : R1 % 10 = y1 / 1000)
    (m02 : R2 % 10 = y2 / 1000)
    (m10 : R0 / 10 % 10 = y0 / 100 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10 % 10)
    (m30 : R0 / 1000 % 10 = y0 % 10)
    (m31 : R1 / 1000 % 10 = y1 % 10)
    (m32 : R2 / 1000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 1000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000 < 10), o0]
  have hh1 : y1 / 1000 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000 < 10), o2]
  have hh2 : y2 / 1000 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, o1, hh0, hh1] at ct0
  rw [hh1, m31, o3, hh2] at ct1
  rw [hh2, m32, o5, hh0] at ct2
  have id0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add y2 R2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, g0] at c20
  rw [m21, g1] at c21
  rw [m22, g2] at c22
  exact LA4C (y0 / 100 % 10) (y0 / 10 % 10) (y1 / 100 % 10) (y1 / 10 % 10) (y2 / 100 % 10) (y2 / 10 % 10) (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (cble _) (cble _) (cble _) c10 c11 c12 c20 c21 c22

lemma coreD4A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 1000 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 1000 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 1000)
    (m01 : R1 % 10 = y1 / 1000)
    (m02 : R2 % 10 = y2 / 1000)
    (m10 : R0 / 10 % 10 = y0 / 100 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10 % 10)
    (m30 : R0 / 1000 % 10 = y0 % 10)
    (m31 : R1 / 1000 % 10 = y1 % 10)
    (m32 : R2 / 1000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 1000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000 < 10), o0]
  have hh1 : y1 / 1000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000 < 10), o2]
  have hh2 : y2 / 1000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, o1, hh0, hh1] at ct0
  rw [hh1, m31, o3, hh2] at ct1
  rw [m32, o5, hh2, hh0] at ct2
  have id0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) = 0 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) = 1 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add R2 y2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, g0] at c20
  rw [m21, g1] at c21
  rw [m22, g2] at c22
  exact LA4A1 (y0 / 100 % 10) (y0 / 10 % 10) (y1 / 100 % 10) (y1 / 10 % 10) (y2 / 100 % 10) (y2 / 10 % 10) (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (cble _) (cble _) (cble _) c10 c11 c12 c20 c21 c22

lemma coreD4A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 1000 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 1000 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 1000)
    (m01 : R1 % 10 = y1 / 1000)
    (m02 : R2 % 10 = y2 / 1000)
    (m10 : R0 / 10 % 10 = y0 / 100 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10 % 10)
    (m30 : R0 / 1000 % 10 = y0 % 10)
    (m31 : R1 / 1000 % 10 = y1 % 10)
    (m32 : R2 / 1000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 1000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000 < 10), o0]
  have hh1 : y1 / 1000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000 < 10), o2]
  have hh2 : y2 / 1000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, o1, hh0, hh1] at ct0
  rw [hh1, m31, o3, hh2] at ct1
  rw [m32, o5, hh2, hh0] at ct2
  have id0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) = 1 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add R2 y2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, g0] at c20
  rw [m21, g1] at c21
  rw [m22, g2] at c22
  exact LA4A2 (y0 / 100 % 10) (y0 / 10 % 10) (y1 / 100 % 10) (y1 / 10 % 10) (y2 / 100 % 10) (y2 / 10 % 10) (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0) (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0) (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (cble _) (cble _) (cble _) c10 c11 c12 c20 c21 c22

lemma coreD5C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10000 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10000 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 10000)
    (m01 : R1 % 10 = y1 / 10000)
    (m02 : R2 % 10 = y2 / 10000)
    (m10 : R0 / 10 % 10 = y0 / 1000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 1000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 1000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 100 % 10)
    (m21 : R1 / 100 % 10 = y1 / 100 % 10)
    (m22 : R2 / 100 % 10 = y2 / 100 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 10 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 10 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 10 % 10)
    (m40 : R0 / 10000 % 10 = y0 % 10)
    (m41 : R1 / 10000 % 10 = y1 % 10)
    (m42 : R2 / 10000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 10000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10000 < 10), o0]
  have hh1 : y1 / 10000 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10000 < 10), o2]
  have hh2 : y2 / 10000 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, o1, hh0, hh1] at ct0
  rw [hh1, m41, o3, hh2] at ct1
  rw [hh2, m42, o5, hh0] at ct2
  have id0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 100000 ≤ R2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c30 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have c31 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have c32 := col_add y2 R2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, g0] at c30
  rw [m31, g1] at c31
  rw [m32, g2] at c32
  obtain ⟨p20, q20, p21, q21, p22, q22, w20, w21, w22, u20, u21, u22⟩ := L2
    (y0 / 1000 % 10)
    (y0 / 10 % 10)
    (y1 / 1000 % 10)
    (y1 / 10 % 10)
    (y2 / 1000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0)
    (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0)
    (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0)
    (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c30
    c31
    c32
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add y2 R2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, w20, u20] at c20
  rw [m21, w21, u21] at c21
  rw [m22, w22, u22] at c22
  exact LM5C (y0 / 100 % 10) (y1 / 100 % 10) (y2 / 100 % 10) c20 c21 c22

lemma coreD5A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10000 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 10000 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 10000 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 10000)
    (m01 : R1 % 10 = y1 / 10000)
    (m02 : R2 % 10 = y2 / 10000)
    (m10 : R0 / 10 % 10 = y0 / 1000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 1000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 1000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 100 % 10)
    (m21 : R1 / 100 % 10 = y1 / 100 % 10)
    (m22 : R2 / 100 % 10 = y2 / 100 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 10 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 10 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 10 % 10)
    (m40 : R0 / 10000 % 10 = y0 % 10)
    (m41 : R1 / 10000 % 10 = y1 % 10)
    (m42 : R2 / 10000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10000 < 10), o0]
  have hh1 : y1 / 10000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10000 < 10), o2]
  have hh2 : y2 / 10000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, o1, hh0, hh1] at ct0
  rw [hh1, m41, o3, hh2] at ct1
  rw [m42, o5, hh2, hh0] at ct2
  have id0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) = 0 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) = 1 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c30 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have c31 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have c32 := col_add R2 y2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, g0] at c30
  rw [m31, g1] at c31
  rw [m32, g2] at c32
  exact LA2f1
    (y0 / 1000 % 10)
    (y0 / 10 % 10)
    (y1 / 1000 % 10)
    (y1 / 10 % 10)
    (y2 / 1000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0)
    (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0)
    (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c30
    c31
    c32

lemma coreD5A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 10000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 10000 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 10000 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 10000)
    (m01 : R1 % 10 = y1 / 10000)
    (m02 : R2 % 10 = y2 / 10000)
    (m10 : R0 / 10 % 10 = y0 / 1000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 1000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 1000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 100 % 10)
    (m21 : R1 / 100 % 10 = y1 / 100 % 10)
    (m22 : R2 / 100 % 10 = y2 / 100 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 10 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 10 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 10 % 10)
    (m40 : R0 / 10000 % 10 = y0 % 10)
    (m41 : R1 / 10000 % 10 = y1 % 10)
    (m42 : R2 / 10000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 10000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 10000 < 10), o0]
  have hh1 : y1 / 10000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 10000 < 10), o2]
  have hh2 : y2 / 10000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 10000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, o1, hh0, hh1] at ct0
  rw [hh1, m41, o3, hh2] at ct1
  rw [m42, o5, hh2, hh0] at ct2
  have id0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0) = 1 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c30 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have c31 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have c32 := col_add R2 y2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, g0] at c30
  rw [m31, g1] at c31
  rw [m32, g2] at c32
  exact LA2f2
    (y0 / 1000 % 10)
    (y0 / 10 % 10)
    (y1 / 1000 % 10)
    (y1 / 10 % 10)
    (y2 / 1000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0)
    (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0)
    (if 1000 ≤ y2 % 1000 + y0 % 1000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c30
    c31
    c32

lemma coreD6C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 100000 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 100000 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 100000)
    (m01 : R1 % 10 = y1 / 100000)
    (m02 : R2 % 10 = y2 / 100000)
    (m10 : R0 / 10 % 10 = y0 / 10000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 1000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 1000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 1000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 100 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 100 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 100 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 10 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 10 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 10 % 10)
    (m50 : R0 / 100000 % 10 = y0 % 10)
    (m51 : R1 / 100000 % 10 = y1 % 10)
    (m52 : R2 / 100000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 100000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100000 < 10), o0]
  have hh1 : y1 / 100000 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100000 < 10), o2]
  have hh2 : y2 / 100000 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, o1, hh0, hh1] at ct0
  rw [hh1, m51, o3, hh2] at ct1
  rw [hh2, m52, o5, hh0] at ct2
  have id0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000000 ≤ R2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100000 ≤ R2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100000 ≤ R2 % 100000 + y0 % 100000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c40 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have c41 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have c42 := col_add y2 R2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, g0] at c40
  rw [m41, g1] at c41
  rw [m42, g2] at c42
  obtain ⟨p20, q20, p21, q21, p22, q22, w20, w21, w22, u20, u21, u22⟩ := L2
    (y0 / 10000 % 10)
    (y0 / 10 % 10)
    (y1 / 10000 % 10)
    (y1 / 10 % 10)
    (y2 / 10000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0)
    (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0)
    (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0)
    (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c40
    c41
    c42
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add y2 R2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, w20] at c20
  rw [m21, w21] at c21
  rw [m22, w22] at c22
  have c30 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have c31 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have c32 := col_add y2 R2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, u20] at c30
  rw [m31, u21] at c31
  rw [m32, u22] at c32
  exact LA6C (y0 / 1000 % 10) (y0 / 100 % 10) (y1 / 1000 % 10) (y1 / 100 % 10) (y2 / 1000 % 10) (y2 / 100 % 10) (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0) (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0) (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num))) (cble _) (cble _) (cble _) c20 c21 c22 c30 c31 c32

lemma coreD6A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100000 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 100000 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 100000 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 100000)
    (m01 : R1 % 10 = y1 / 100000)
    (m02 : R2 % 10 = y2 / 100000)
    (m10 : R0 / 10 % 10 = y0 / 10000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 1000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 1000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 1000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 100 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 100 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 100 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 10 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 10 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 10 % 10)
    (m50 : R0 / 100000 % 10 = y0 % 10)
    (m51 : R1 / 100000 % 10 = y1 % 10)
    (m52 : R2 / 100000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 100000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100000 < 10), o0]
  have hh1 : y1 / 100000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100000 < 10), o2]
  have hh2 : y2 / 100000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, o1, hh0, hh1] at ct0
  rw [hh1, m51, o3, hh2] at ct1
  rw [m52, o5, hh2, hh0] at ct2
  have id0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) = 0 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) = 1 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c40 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have c41 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have c42 := col_add R2 y2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, g0] at c40
  rw [m41, g1] at c41
  rw [m42, g2] at c42
  exact LA2f1
    (y0 / 10000 % 10)
    (y0 / 10 % 10)
    (y1 / 10000 % 10)
    (y1 / 10 % 10)
    (y2 / 10000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0)
    (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0)
    (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c40
    c41
    c42

lemma coreD6A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 100000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 100000 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 100000 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 100000)
    (m01 : R1 % 10 = y1 / 100000)
    (m02 : R2 % 10 = y2 / 100000)
    (m10 : R0 / 10 % 10 = y0 / 10000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 10000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 10000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 1000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 1000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 1000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 100 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 100 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 100 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 10 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 10 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 10 % 10)
    (m50 : R0 / 100000 % 10 = y0 % 10)
    (m51 : R1 / 100000 % 10 = y1 % 10)
    (m52 : R2 / 100000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 100000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 100000 < 10), o0]
  have hh1 : y1 / 100000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 100000 < 10), o2]
  have hh2 : y2 / 100000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 100000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, o1, hh0, hh1] at ct0
  rw [hh1, m51, o3, hh2] at ct1
  rw [m52, o5, hh2, hh0] at ct2
  have id0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0) = 1 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c40 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have c41 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have c42 := col_add R2 y2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, g0] at c40
  rw [m41, g1] at c41
  rw [m42, g2] at c42
  exact LA2f2
    (y0 / 10000 % 10)
    (y0 / 10 % 10)
    (y1 / 10000 % 10)
    (y1 / 10 % 10)
    (y2 / 10000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0)
    (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0)
    (if 10000 ≤ y2 % 10000 + y0 % 10000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c40
    c41
    c42

lemma coreD7C (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 1000000 = 8) (o3 : y1 % 10 = 2)
    (o4 : y2 / 1000000 = 5) (o5 : y2 % 10 = 4)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : y2 = R2 + y0)
    (m00 : R0 % 10 = y0 / 1000000)
    (m01 : R1 % 10 = y1 / 1000000)
    (m02 : R2 % 10 = y2 / 1000000)
    (m10 : R0 / 10 % 10 = y0 / 100000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 1000 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 1000 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 1000 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 100 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 100 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 100 % 10)
    (m50 : R0 / 100000 % 10 = y0 / 10 % 10)
    (m51 : R1 / 100000 % 10 = y1 / 10 % 10)
    (m52 : R2 / 100000 % 10 = y2 / 10 % 10)
    (m60 : R0 / 1000000 % 10 = y0 % 10)
    (m61 : R1 / 1000000 % 10 = y1 % 10)
    (m62 : R2 / 1000000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ R2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    have e3 := m02
    have e4 := o4
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have hh0 : y0 / 1000000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000000 < 10), o0]
  have hh1 : y1 / 1000000 % 10 = 8 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000000 < 10), o2]
  have hh2 : y2 / 1000000 % 10 = 5 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000000) (10000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000000) (10000000) rfl (by norm_num) e1
  have ct2 := col_add y2 R2 y0 (1000000) (10000000) rfl (by norm_num) e2
  rw [m60, o1, hh0, hh1] at ct0
  rw [hh1, m61, o3, hh2] at ct1
  rw [hh2, m62, o5, hh0] at ct2
  have id0 : (if 10000000 ≤ y0 % 10000000 + y1 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000000 ≤ R1 % 10000000 + y2 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000000 ≤ R2 % 10000000 + y0 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000000 ≤ R2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000000 ≤ R2 % 1000000 + y0 % 1000000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add y2 R2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c50 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have c51 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have c52 := col_add y2 R2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, g0] at c50
  rw [m51, g1] at c51
  rw [m52, g2] at c52
  obtain ⟨p20, q20, p21, q21, p22, q22, w20, w21, w22, u20, u21, u22⟩ := L2
    (y0 / 100000 % 10)
    (y0 / 10 % 10)
    (y1 / 100000 % 10)
    (y1 / 10 % 10)
    (y2 / 100000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ R2 % 100 + y0 % 100 then 1 else 0)
    (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0)
    (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0)
    (if 100000 ≤ R2 % 100000 + y0 % 100000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c50
    c51
    c52
  have c20 := col_add R0 y0 y1 (100) (1000) rfl (by norm_num) e0
  have c21 := col_add y1 R1 y2 (100) (1000) rfl (by norm_num) e1
  have c22 := col_add y2 R2 y0 (100) (1000) rfl (by norm_num) e2
  rw [m20, w20] at c20
  rw [m21, w21] at c21
  rw [m22, w22] at c22
  have c40 := col_add R0 y0 y1 (10000) (100000) rfl (by norm_num) e0
  have c41 := col_add y1 R1 y2 (10000) (100000) rfl (by norm_num) e1
  have c42 := col_add y2 R2 y0 (10000) (100000) rfl (by norm_num) e2
  rw [m40, u20] at c40
  rw [m41, u21] at c41
  rw [m42, u22] at c42
  obtain ⟨p30, q30, p31, q31, p32, q32, w30, w31, w32, u30, u31, u32⟩ := L3
    (y0 / 10000 % 10)
    (y0 / 100 % 10)
    (y1 / 10000 % 10)
    (y1 / 100 % 10)
    (y2 / 10000 % 10)
    (y2 / 100 % 10)
    (if 1000 ≤ y0 % 1000 + y1 % 1000 then 1 else 0)
    (if 1000 ≤ R1 % 1000 + y2 % 1000 then 1 else 0)
    (if 1000 ≤ R2 % 1000 + y0 % 1000 then 1 else 0)
    (if 10000 ≤ y0 % 10000 + y1 % 10000 then 1 else 0)
    (if 10000 ≤ R1 % 10000 + y2 % 10000 then 1 else 0)
    (if 10000 ≤ R2 % 10000 + y0 % 10000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c20
    c21
    c22
    c40
    c41
    c42
  have c30 := col_add R0 y0 y1 (1000) (10000) rfl (by norm_num) e0
  have c31 := col_add y1 R1 y2 (1000) (10000) rfl (by norm_num) e1
  have c32 := col_add y2 R2 y0 (1000) (10000) rfl (by norm_num) e2
  rw [m30, w30, u30] at c30
  rw [m31, w31, u31] at c31
  rw [m32, w32, u32] at c32
  exact LM7C (y0 / 1000 % 10) (y1 / 1000 % 10) (y2 / 1000 % 10) c30 c31 c32

lemma coreD7A1 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000000 = 1) (o1 : y0 % 10 = 8)
    (o2 : y1 / 1000000 = 7) (o3 : y1 % 10 = 3)
    (o4 : y2 / 1000000 = 4) (o5 : y2 % 10 = 6)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 1000000)
    (m01 : R1 % 10 = y1 / 1000000)
    (m02 : R2 % 10 = y2 / 1000000)
    (m10 : R0 / 10 % 10 = y0 / 100000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 1000 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 1000 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 1000 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 100 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 100 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 100 % 10)
    (m50 : R0 / 100000 % 10 = y0 / 10 % 10)
    (m51 : R1 / 100000 % 10 = y1 / 10 % 10)
    (m52 : R2 / 100000 % 10 = y2 / 10 % 10)
    (m60 : R0 / 1000000 % 10 = y0 % 10)
    (m61 : R1 / 1000000 % 10 = y1 % 10)
    (m62 : R2 / 1000000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 1000000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000000 < 10), o0]
  have hh1 : y1 / 1000000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000000 < 10), o2]
  have hh2 : y2 / 1000000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000000) (10000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000000) (10000000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (1000000) (10000000) rfl (by norm_num) e2
  rw [m60, o1, hh0, hh1] at ct0
  rw [hh1, m61, o3, hh2] at ct1
  rw [m62, o5, hh2, hh0] at ct2
  have id0 : (if 10000000 ≤ y0 % 10000000 + y1 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) = 0 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000000 ≤ R1 % 10000000 + y2 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) = 0 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000000 ≤ y2 % 10000000 + y0 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) = 1 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c50 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have c51 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have c52 := col_add R2 y2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, g0] at c50
  rw [m51, g1] at c51
  rw [m52, g2] at c52
  exact LA2f1
    (y0 / 100000 % 10)
    (y0 / 10 % 10)
    (y1 / 100000 % 10)
    (y1 / 10 % 10)
    (y2 / 100000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0)
    (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0)
    (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c50
    c51
    c52

lemma coreD7A2 (y0 y1 y2 R0 R1 R2 : ℕ)
    (o0 : y0 / 1000000 = 1) (o1 : y0 % 10 = 9)
    (o2 : y1 / 1000000 = 7) (o3 : y1 % 10 = 2)
    (o4 : y2 / 1000000 = 4) (o5 : y2 % 10 = 5)
    (e0 : R0 = y0 + y1) (e1 : y1 = R1 + y2) (e2 : R2 = y2 + y0)
    (m00 : R0 % 10 = y0 / 1000000)
    (m01 : R1 % 10 = y1 / 1000000)
    (m02 : R2 % 10 = y2 / 1000000)
    (m10 : R0 / 10 % 10 = y0 / 100000 % 10)
    (m11 : R1 / 10 % 10 = y1 / 100000 % 10)
    (m12 : R2 / 10 % 10 = y2 / 100000 % 10)
    (m20 : R0 / 100 % 10 = y0 / 10000 % 10)
    (m21 : R1 / 100 % 10 = y1 / 10000 % 10)
    (m22 : R2 / 100 % 10 = y2 / 10000 % 10)
    (m30 : R0 / 1000 % 10 = y0 / 1000 % 10)
    (m31 : R1 / 1000 % 10 = y1 / 1000 % 10)
    (m32 : R2 / 1000 % 10 = y2 / 1000 % 10)
    (m40 : R0 / 10000 % 10 = y0 / 100 % 10)
    (m41 : R1 / 10000 % 10 = y1 / 100 % 10)
    (m42 : R2 / 10000 % 10 = y2 / 100 % 10)
    (m50 : R0 / 100000 % 10 = y0 / 10 % 10)
    (m51 : R1 / 100000 % 10 = y1 / 10 % 10)
    (m52 : R2 / 100000 % 10 = y2 / 10 % 10)
    (m60 : R0 / 1000000 % 10 = y0 % 10)
    (m61 : R1 / 1000000 % 10 = y1 % 10)
    (m62 : R2 / 1000000 % 10 = y2 % 10)
    : False := by
  have v0 : (if 10 ≤ y0 % 10 + y1 % 10 then 1 else 0) = 1 := by
    have e1 := o1
    have e2 := o3
    clear * - e1 e2
    exact if_pos (by omega)
  have v1 : (if 10 ≤ R1 % 10 + y2 % 10 then 1 else 0) = 1 := by
    have e1 := o3
    have e2 := o5
    have e3 := m01
    have e4 := o2
    clear * - e1 e2 e3 e4
    exact if_pos (by omega)
  have v2 : (if 10 ≤ y2 % 10 + y0 % 10 then 1 else 0) = 1 := by
    have e1 := o5
    have e2 := o1
    clear * - e1 e2
    exact if_pos (by omega)
  have hh0 : y0 / 1000000 % 10 = 1 := by
    rw [Nat.mod_eq_of_lt (by rw [o0]; norm_num : y0 / 1000000 < 10), o0]
  have hh1 : y1 / 1000000 % 10 = 7 := by
    rw [Nat.mod_eq_of_lt (by rw [o2]; norm_num : y1 / 1000000 < 10), o2]
  have hh2 : y2 / 1000000 % 10 = 4 := by
    rw [Nat.mod_eq_of_lt (by rw [o4]; norm_num : y2 / 1000000 < 10), o4]
  have ct0 := col_add R0 y0 y1 (1000000) (10000000) rfl (by norm_num) e0
  have ct1 := col_add y1 R1 y2 (1000000) (10000000) rfl (by norm_num) e1
  have ct2 := col_add R2 y2 y0 (1000000) (10000000) rfl (by norm_num) e2
  rw [m60, o1, hh0, hh1] at ct0
  rw [hh1, m61, o3, hh2] at ct1
  rw [m62, o5, hh2, hh0] at ct2
  have id0 : (if 10000000 ≤ y0 % 10000000 + y1 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g0 : (if 1000000 ≤ y0 % 1000000 + y1 % 1000000 then 1 else 0) = 1 := by
    have e1 := ct0
    have e2 := ig0
    have e3 := id0
    clear * - e1 e2 e3
    omega
  have id1 : (if 10000000 ≤ R1 % 10000000 + y2 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g1 : (if 1000000 ≤ R1 % 1000000 + y2 % 1000000 then 1 else 0) = 1 := by
    have e1 := ct1
    have e2 := ig1
    have e3 := id1
    clear * - e1 e2 e3
    omega
  have id2 : (if 10000000 ≤ y2 % 10000000 + y0 % 10000000 then 1 else 0) ≤ 1 := cble _
  have ig2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) ≤ 1 := cble _
  have g2 : (if 1000000 ≤ y2 % 1000000 + y0 % 1000000 then 1 else 0) = 0 := by
    have e1 := ct2
    have e2 := ig2
    have e3 := id2
    clear * - e1 e2 e3
    omega
  have c10 := col_add R0 y0 y1 (10) (100) rfl (by norm_num) e0
  have c11 := col_add y1 R1 y2 (10) (100) rfl (by norm_num) e1
  have c12 := col_add R2 y2 y0 (10) (100) rfl (by norm_num) e2
  rw [m10, v0] at c10
  rw [m11, v1] at c11
  rw [m12, v2] at c12
  have c50 := col_add R0 y0 y1 (100000) (1000000) rfl (by norm_num) e0
  have c51 := col_add y1 R1 y2 (100000) (1000000) rfl (by norm_num) e1
  have c52 := col_add R2 y2 y0 (100000) (1000000) rfl (by norm_num) e2
  rw [m50, g0] at c50
  rw [m51, g1] at c51
  rw [m52, g2] at c52
  exact LA2f2
    (y0 / 100000 % 10)
    (y0 / 10 % 10)
    (y1 / 100000 % 10)
    (y1 / 10 % 10)
    (y2 / 100000 % 10)
    (y2 / 10 % 10)
    (if 100 ≤ y0 % 100 + y1 % 100 then 1 else 0)
    (if 100 ≤ R1 % 100 + y2 % 100 then 1 else 0)
    (if 100 ≤ y2 % 100 + y0 % 100 then 1 else 0)
    (if 100000 ≤ y0 % 100000 + y1 % 100000 then 1 else 0)
    (if 100000 ≤ R1 % 100000 + y2 % 100000 then 1 else 0)
    (if 100000 ≤ y2 % 100000 + y0 % 100000 then 1 else 0)
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (Nat.le_of_succ_le_succ (Nat.mod_lt _ (by norm_num)))
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    (cble _)
    c10
    c11
    c12
    c50
    c51
    c52

lemma killOrbit2C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 2) (hn1 : numd y1 = 2) (hn2 : numd y2 = 2)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10)
    (hS2 : y2 % 10 < y2 / 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 10 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 10 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 10 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh0' : y0 / 10 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 10 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh1' : y1 / 10 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 10 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh2' : y2 / 10 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 10) (y0 % 10) (y1 / 10) (y1 % 10)
    (y2 / 10) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 10 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 10 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 10 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  have m11 : rev y1 / 10 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  have m12 : rev y2 / 10 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD2C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12

lemma killOrbit2A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 2) (hn1 : numd y1 = 2) (hn2 : numd y2 = 2)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10)
    (hS2 : y2 / 10 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 10 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 10 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 10 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh0' : y0 / 10 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 10 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh1' : y1 / 10 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 10 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have bh2' : y2 / 10 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 10) (y0 % 10) (y1 / 10) (y1 % 10)
    (y2 / 10) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 10 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 10 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 10 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (2:ℕ) - 1 = 1 from by norm_num, show (10:ℕ)^1 = 10 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  have m11 : rev y1 / 10 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  have m12 : rev y2 / 10 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 2)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD2A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12
  · exact coreD2A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12

lemma killOrbit3C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 3) (hn1 : numd y1 = 3) (hn2 : numd y2 = 3)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 100 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 100)
    (hS2 : y2 % 10 < y2 / 100) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 100 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 100 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 100 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 100 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh0' : y0 / 100 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 100 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh1' : y1 / 100 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 100 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh2' : y2 / 100 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 100) (y0 % 10) (y1 / 100) (y1 % 10)
    (y2 / 100) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 100 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 100 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 100 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 3)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 3)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 3)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  have m21 : rev y1 / 100 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  have m22 : rev y2 / 100 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD3C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12 m20 m21 m22

lemma killOrbit3A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 3) (hn1 : numd y1 = 3) (hn2 : numd y2 = 3)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 100 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 100)
    (hS2 : y2 / 100 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 100 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 100 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 100 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 100 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh0' : y0 / 100 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 100 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh1' : y1 / 100 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 100 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have bh2' : y2 / 100 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 100) (y0 % 10) (y1 / 100) (y1 % 10)
    (y2 / 100) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 100 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 100 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 100 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (3:ℕ) - 1 = 2 from by norm_num, show (10:ℕ)^2 = 100 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 3)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 3)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 3)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  have m21 : rev y1 / 100 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  have m22 : rev y2 / 100 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 3)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD3A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22
  · exact coreD3A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22

lemma killOrbit4C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 4) (hn1 : numd y1 = 4) (hn2 : numd y2 = 4)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 1000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 1000)
    (hS2 : y2 % 10 < y2 / 1000) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 1000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 1000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 1000 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 1000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh0' : y0 / 1000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 1000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh1' : y1 / 1000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 1000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh2' : y2 / 1000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 1000) (y0 % 10) (y1 / 1000) (y1 % 10)
    (y2 / 1000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 1000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 1000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 1000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 4)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 4)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 4)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 4)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 4)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 4)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  have m31 : rev y1 / 1000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  have m32 : rev y2 / 1000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD4C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32

lemma killOrbit4A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 4) (hn1 : numd y1 = 4) (hn2 : numd y2 = 4)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 1000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 1000)
    (hS2 : y2 / 1000 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 1000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 1000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 1000 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 1000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh0' : y0 / 1000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 1000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh1' : y1 / 1000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 1000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have bh2' : y2 / 1000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 1000) (y0 % 10) (y1 / 1000) (y1 % 10)
    (y2 / 1000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 1000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 1000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 1000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (4:ℕ) - 1 = 3 from by norm_num, show (10:ℕ)^3 = 1000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 4)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 4)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 4)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 4)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 4)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 4)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  have m31 : rev y1 / 1000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  have m32 : rev y2 / 1000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 4)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD4A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32
  · exact coreD4A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32

lemma killOrbit5C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 5) (hn1 : numd y1 = 5) (hn2 : numd y2 = 5)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10000)
    (hS2 : y2 % 10 < y2 / 10000) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 10000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 10000 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 10000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh0' : y0 / 10000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 10000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh1' : y1 / 10000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 10000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh2' : y2 / 10000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 10000) (y0 % 10) (y1 / 10000) (y1 % 10)
    (y2 / 10000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 10000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 10000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 10000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 5)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 5)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 5)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 5)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 5)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 5)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 5)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 5)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 5)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  have m41 : rev y1 / 10000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  have m42 : rev y2 / 10000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD5C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42

lemma killOrbit5A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 5) (hn1 : numd y1 = 5) (hn2 : numd y2 = 5)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 10000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 10000)
    (hS2 : y2 / 10000 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 10000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 10000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 10000 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 10000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh0' : y0 / 10000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 10000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh1' : y1 / 10000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 10000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have bh2' : y2 / 10000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 10000) (y0 % 10) (y1 / 10000) (y1 % 10)
    (y2 / 10000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 10000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 10000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 10000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (5:ℕ) - 1 = 4 from by norm_num, show (10:ℕ)^4 = 10000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 5)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 5)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 5)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 5)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 5)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 5)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 5)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 5)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 5)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  have m41 : rev y1 / 10000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  have m42 : rev y2 / 10000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 5)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD5A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42
  · exact coreD5A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42

lemma killOrbit6C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 6) (hn1 : numd y1 = 6) (hn2 : numd y2 = 6)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 100000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 100000)
    (hS2 : y2 % 10 < y2 / 100000) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 100000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 100000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 100000 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 100000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh0' : y0 / 100000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 100000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh1' : y1 / 100000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 100000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh2' : y2 / 100000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 100000) (y0 % 10) (y1 / 100000) (y1 % 10)
    (y2 / 100000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 100000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 100000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 100000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 10000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 6)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 10000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 6)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 10000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 6)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 6)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 6)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 6)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 6)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 6)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 6)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 6)
    exact e
  have m41 : rev y1 / 10000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 6)
    exact e
  have m42 : rev y2 / 10000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 6)
    exact e
  have m50 : rev y0 / 100000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  have m51 : rev y1 / 100000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  have m52 : rev y2 / 100000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD6C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52

lemma killOrbit6A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 6) (hn1 : numd y1 = 6) (hn2 : numd y2 = 6)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 100000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 100000)
    (hS2 : y2 / 100000 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 100000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 100000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 100000 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 100000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh0' : y0 / 100000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 100000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh1' : y1 / 100000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 100000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have bh2' : y2 / 100000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 100000) (y0 % 10) (y1 / 100000) (y1 % 10)
    (y2 / 100000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 100000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 100000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 100000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (6:ℕ) - 1 = 5 from by norm_num, show (10:ℕ)^5 = 100000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 10000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 6)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 10000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 6)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 10000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 6)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 6)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 6)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 6)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 6)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 6)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 6)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 6)
    exact e
  have m41 : rev y1 / 10000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 6)
    exact e
  have m42 : rev y2 / 10000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 6)
    exact e
  have m50 : rev y0 / 100000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  have m51 : rev y1 / 100000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  have m52 : rev y2 / 100000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (5:ℕ) < 6)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD6A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52
  · exact coreD6A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52

lemma killOrbit7C (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 7) (hn1 : numd y1 = 7) (hn2 : numd y2 = 7)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 1000000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 1000000)
    (hS2 : y2 % 10 < y2 / 1000000) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 1000000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 1000000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 / 1000000 = y2 % 10 + D2 := by
    rcases od2 with h | h
    · exact h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : y2 = rev y2 + y0 := (a2m hS2).symm
  have bh0 : 1 ≤ y0 / 1000000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh0' : y0 / 1000000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 1000000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh1' : y1 / 1000000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 1000000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh2' : y2 / 1000000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have hL0 := L0
    (y0 / 1000000) (y0 % 10) (y1 / 1000000) (y1 % 10)
    (y2 / 1000000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 1000000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 1000000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 1000000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 100000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 7)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 100000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 7)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 100000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 7)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 10000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 7)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 10000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 7)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 10000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 7)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 7)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 7)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 7)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 7)
    exact e
  have m41 : rev y1 / 10000 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 7)
    exact e
  have m42 : rev y2 / 10000 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 7)
    exact e
  have m50 : rev y0 / 100000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (5:ℕ) < 7)
    exact e
  have m51 : rev y1 / 100000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (5:ℕ) < 7)
    exact e
  have m52 : rev y2 / 100000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (5:ℕ) < 7)
    exact e
  have m60 : rev y0 / 1000000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  have m61 : rev y1 / 1000000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  have m62 : rev y2 / 1000000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩
  exact coreD7C y0 y1 y2 (rev y0) (rev y1) (rev y2)
    o0 o1 o2 o3 o4 o5 e0 e1 e2
    m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52 m60 m61 m62

lemma killOrbit7A (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 7) (hn1 : numd y1 = 7) (hn2 : numd y2 = 7)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0)
    (hS0 : y0 / 1000000 < y0 % 10)
    (hS1 : y1 % 10 < y1 / 1000000)
    (hS2 : y2 / 1000000 < y2 % 10) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at od2 lD2 hD2 a2p a2m
  have ed0 : y0 % 10 = y0 / 1000000 + D0 := by
    rcases od0 with h | h
    · exfalso
      have e1 := hD0lo
      have e2 := hS0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have ed1 : y1 / 1000000 = y1 % 10 + D1 := by
    rcases od1 with h | h
    · exact h
    · exfalso
      have e1 := hD1lo
      have e2 := hS1
      have e3 := h
      clear * - e1 e2 e3
      omega
  have ed2 : y2 % 10 = y2 / 1000000 + D2 := by
    rcases od2 with h | h
    · exfalso
      have e1 := hD2lo
      have e2 := hS2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · exact h
  have e0 : rev y0 = y0 + y1 := (a0p hS0).symm
  have e1 : y1 = rev y1 + y2 := (a1m hS1).symm
  have e2 : rev y2 = y2 + y0 := (a2p hS2).symm
  have bh0 : 1 ≤ y0 / 1000000 := by
    have e := lead_pos y0 hy0
    rwa [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh0' : y0 / 1000000 ≤ 9 := by
    have e := lead_lt10 y0 hy0
    rw [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have bh1 : 1 ≤ y1 / 1000000 := by
    have e := lead_pos y1 hy1
    rwa [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh1' : y1 / 1000000 ≤ 9 := by
    have e := lead_lt10 y1 hy1
    rw [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have bh2 : 1 ≤ y2 / 1000000 := by
    have e := lead_pos y2 hy2
    rwa [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have bh2' : y2 / 1000000 ≤ 9 := by
    have e := lead_lt10 y2 hy2
    rw [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e; omega
  have hL0 := L0A
    (y0 / 1000000) (y0 % 10) (y1 / 1000000) (y1 % 10)
    (y2 / 1000000) (y2 % 10) D0 D1 D2
    hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
    bh0 bh0' bh1 bh1' bh2 bh2'
    ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  have m00 : rev y0 % 10 = y0 / 1000000 := by
    have e := rev_mod y0 hy0
    rwa [hn0, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m01 : rev y1 % 10 = y1 / 1000000 := by
    have e := rev_mod y1 hy1
    rwa [hn1, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m02 : rev y2 % 10 = y2 / 1000000 := by
    have e := rev_mod y2 hy2
    rwa [hn2, show (7:ℕ) - 1 = 6 from by norm_num, show (10:ℕ)^6 = 1000000 from by norm_num] at e
  have m10 : rev y0 / 10 % 10 = y0 / 100000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (1:ℕ) < 7)
    exact e
  have m11 : rev y1 / 10 % 10 = y1 / 100000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (1:ℕ) < 7)
    exact e
  have m12 : rev y2 / 10 % 10 = y2 / 100000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (1:ℕ) < 7)
    exact e
  have m20 : rev y0 / 100 % 10 = y0 / 10000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (2:ℕ) < 7)
    exact e
  have m21 : rev y1 / 100 % 10 = y1 / 10000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (2:ℕ) < 7)
    exact e
  have m22 : rev y2 / 100 % 10 = y2 / 10000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (2:ℕ) < 7)
    exact e
  have m30 : rev y0 / 1000 % 10 = y0 / 1000 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (3:ℕ) < 7)
    exact e
  have m31 : rev y1 / 1000 % 10 = y1 / 1000 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (3:ℕ) < 7)
    exact e
  have m32 : rev y2 / 1000 % 10 = y2 / 1000 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (3:ℕ) < 7)
    exact e
  have m40 : rev y0 / 10000 % 10 = y0 / 100 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (4:ℕ) < 7)
    exact e
  have m41 : rev y1 / 10000 % 10 = y1 / 100 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (4:ℕ) < 7)
    exact e
  have m42 : rev y2 / 10000 % 10 = y2 / 100 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (4:ℕ) < 7)
    exact e
  have m50 : rev y0 / 100000 % 10 = y0 / 10 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (5:ℕ) < 7)
    exact e
  have m51 : rev y1 / 100000 % 10 = y1 / 10 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (5:ℕ) < 7)
    exact e
  have m52 : rev y2 / 100000 % 10 = y2 / 10 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (5:ℕ) < 7)
    exact e
  have m60 : rev y0 / 1000000 % 10 = y0 % 10 := by
    have e := mir hn0 hz0 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  have m61 : rev y1 / 1000000 % 10 = y1 % 10 := by
    have e := mir hn1 hz1 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  have m62 : rev y2 / 1000000 % 10 = y2 % 10 := by
    have e := mir hn2 hz2 (by norm_num : (6:ℕ) < 7)
    simpa [Nat.div_one] using e
  rcases hL0 with ⟨o0, o1, o2, o3, o4, o5⟩ | ⟨o0, o1, o2, o3, o4, o5⟩
  · exact coreD7A1 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52 m60 m61 m62
  · exact coreD7A2 y0 y1 y2 (rev y0) (rev y1) (rev y2)
      o0 o1 o2 o3 o4 o5 e0 e1 e2
      m00 m01 m02 m10 m11 m12 m20 m21 m22 m30 m31 m32 m40 m41 m42 m50 m51 m52 m60 m61 m62

lemma rev10 (x : ℕ) (hx : x ≠ 0) (h : x < 10) : rev x = x := by
  unfold rev
  rw [Nat.digits_of_lt 10 x hx h]
  simp [Nat.ofDigits]

-- single-digit cycle element: step y0 = 0 kills the cycle
lemma killD1 (y0 y1 y2 : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = 1) (hn1 : numd y1 = 1) (hn2 : numd y2 = 1) : False := by
  have hlt : y0 < 10 := (numd_le_iff y0 1 hy0).mp (by rw [hn0])
  have hr : rev y0 = y0 := rev10 y0 hy0 hlt
  have hs : step y0 = 0 := by unfold step; rw [hr]; simp
  have e1 : y1 = 0 := by rw [← s01]; exact hs
  rw [e1] at hn1
  have e0 : numd 0 = 0 := by simp [numd]
  rw [e0] at hn1
  omega
-- universal dispatcher: all digit counts, hz given
lemma killall (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d)
    (hz0 : y0 % 10 ≠ 0) (hz1 : y1 % 10 ≠ 0) (hz2 : y2 % 10 ≠ 0) : False := by
  obtain ⟨D0, hD0lo, hD0hi, od0, lD0, hD0, a0p, a0m⟩ :=
    os y0 hy0 (by rw [s01]; exact hy1) (by rw [s01, hn1, hn0]) hz0
  obtain ⟨D1, hD1lo, hD1hi, od1, lD1, hD1, a1p, a1m⟩ :=
    os y1 hy1 (by rw [s12]; exact hy2) (by rw [s12, hn2, hn1]) hz1
  obtain ⟨D2, hD2lo, hD2hi, od2, lD2, hD2, a2p, a2m⟩ :=
    os y2 hy2 (by rw [s20]; exact hy0) (by rw [s20, hn0, hn2]) hz2
  simp only [hn0, s01] at od0 lD0 hD0 a0p a0m
  simp only [hn1, s12] at od1 lD1 hD1 a1p a1m
  simp only [hn2, s20] at od2 lD2 hD2 a2p a2m
  have bh0 : 1 ≤ y0 / 10 ^ (d - 1) := by rw [← hn0]; exact lead_pos y0 hy0
  have bh0' : y0 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y0 hy0
    rw [hn0] at this; omega
  have bh1 : 1 ≤ y1 / 10 ^ (d - 1) := by rw [← hn1]; exact lead_pos y1 hy1
  have bh1' : y1 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y1 hy1
    rw [hn1] at this; omega
  have bh2 : 1 ≤ y2 / 10 ^ (d - 1) := by rw [← hn2]; exact lead_pos y2 hy2
  have bh2' : y2 / 10 ^ (d - 1) ≤ 9 := by
    have := lead_lt10 y2 hy2
    rw [hn2] at this; omega
  have hdlo : 1 ≤ d := by rw [← hn0]; exact numd_pos y0 hy0
  rcases lt_trichotomy (y0 / 10 ^ (d - 1)) (y0 % 10) with s0 | s0 | s0 <;>
  rcases lt_trichotomy (y1 / 10 ^ (d - 1)) (y1 % 10) with s1 | s1 | s1 <;>
  rcases lt_trichotomy (y2 / 10 ^ (d - 1)) (y2 % 10) with s2 | s2 | s2
  · -- +-=+-=+-=
    have ed0 : y0 % 10 = y0 / 10 ^ (d - 1) + D0 := by
      rcases od0 with h | h
      · exfalso
        have e1 := hD0lo
        have e2 := s0
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    have ed1 : y1 % 10 = y1 / 10 ^ (d - 1) + D1 := by
      rcases od1 with h | h
      · exfalso
        have e1 := hD1lo
        have e2 := s1
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    have ed2 : y2 % 10 = y2 / 10 ^ (d - 1) + D2 := by
      rcases od2 with h | h
      · exfalso
        have e1 := hD2lo
        have e2 := s2
        have e3 := h
        clear * - e1 e2 e3
        omega
      · exact h
    exact L0pp _ _ _ _ _ _ D0 D1 D2
      hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
      bh0 bh0' bh1 bh1' bh2 bh2'
      ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
  · -- +-=+-==
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-=+-=-
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitA y1 y2 y0 d hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hd8 hz1 hz2 hz0 s1 s2 s0
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit3A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit4A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit5A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit6A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit7A y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0

  · -- +-==+-=
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-===
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-==-
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-=-+-=
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitA y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hd8 hz0 hz1 hz2 s0 s1 s2
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit3A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit4A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit5A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit6A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit7A y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2

  · -- +-=-=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- +-=--
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitC y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hd8 hz0 hz1 hz2 s0 s1 s2
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit3C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit4C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit5C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit6C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2
      · exact killOrbit7C y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2 s0 s1 s2

  · -- =+-=+-=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =+-==
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =+-=-
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ==+-=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ===
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ==-
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =-+-=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =-=
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- =--
    rcases od0 with h | h
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD0lo
      have e2 := s0
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -+-=+-=
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitA y2 y0 y1 d hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hd8 hz2 hz0 hz1 s2 s0 s1
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit3A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit4A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit5A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit6A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit7A y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1

  · -- -+-==
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -+-=-
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitC y1 y2 y0 d hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hd8 hz1 hz2 hz0 s1 s2 s0
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit3C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit4C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit5C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit6C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0
      · exact killOrbit7C y1 y2 y0 hy1 hy2 hy0 s12 s20 s01 hn1 hn2 hn0 hz1 hz2 hz0 s1 s2 s0

  · -- -=+-=
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -==
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- -=-
    rcases od1 with h | h
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD1lo
      have e2 := s1
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- --+-=
    by_cases hd8 : (8:ℕ) ≤ d
    · exact kill_orbitC y2 y0 y1 d hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hd8 hz2 hz0 hz1 s2 s0 s1
    · have hd7 : d ≤ 7 := by omega
      interval_cases d
      · exact killD1 y0 y1 y2 hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2
      · exact killOrbit2C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit3C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit4C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit5C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit6C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1
      · exact killOrbit7C y2 y0 y1 hy2 hy0 hy1 s20 s01 s12 hn2 hn0 hn1 hz2 hz0 hz1 s2 s0 s1

  · -- --=
    rcases od2 with h | h
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
    · have e1 := hD2lo
      have e2 := s2
      have e3 := h
      clear * - e1 e2 e3
      omega
  · -- ---
    have ed0 : y0 / 10 ^ (d - 1) = y0 % 10 + D0 := by
      rcases od0 with h | h
      · exact h
      · exfalso
        have e1 := hD0lo
        have e2 := s0
        have e3 := h
        clear * - e1 e2 e3
        omega
    have ed1 : y1 / 10 ^ (d - 1) = y1 % 10 + D1 := by
      rcases od1 with h | h
      · exact h
      · exfalso
        have e1 := hD1lo
        have e2 := s1
        have e3 := h
        clear * - e1 e2 e3
        omega
    have ed2 : y2 / 10 ^ (d - 1) = y2 % 10 + D2 := by
      rcases od2 with h | h
      · exact h
      · exfalso
        have e1 := hD2lo
        have e2 := s2
        have e3 := h
        clear * - e1 e2 e3
        omega
    exact L0mm _ _ _ _ _ _ D0 D1 D2
      hD0lo hD0hi hD1lo hD1hi hD2lo hD2hi
      bh0 bh0' bh1 bh1' bh2 bh2'
      ed0 ed1 ed2 lD0 lD1 lD2 hD0 hD1 hD2
-- wrapper: derive hz via hzk on predecessors
lemma killallW (y0 y1 y2 : ℕ) (d : ℕ)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (s01 : step y0 = y1) (s12 : step y1 = y2) (s20 : step y2 = y0)
    (hn0 : numd y0 = d) (hn1 : numd y1 = d) (hn2 : numd y2 = d) : False := by
  have hz0 : y0 % 10 ≠ 0 := fun h =>
    hzk y2 y0 s20 (hn0.trans hn2.symm) hy2 hy0 h
  have hz1 : y1 % 10 ≠ 0 := fun h =>
    hzk y0 y1 s01 (hn1.trans hn0.symm) hy0 hy1 h
  have hz2 : y2 % 10 ≠ 0 := fun h =>
    hzk y1 y2 s12 (hn2.trans hn1.symm) hy1 hy2 h
  exact killall y0 y1 y2 d hy0 hy1 hy2 s01 s12 s20 hn0 hn1 hn2 hz0 hz1 hz2

-- no 3-cycle for k = 3
lemma no3 (n : ℕ) (h : ExactPeriod n 3) : False := by
  have h3 : step (step (step n)) = n := h.1
  have hs1 : step n ≠ n := h.2 1 (by norm_num) (by norm_num)
  have hn0 : n ≠ 0 := fun h => hs1 (by rw [h]; exact step_zero)
  have hy1 : step n ≠ 0 := fun h => hn0 (by
    have a : step (step n) = 0 := by rw [h]; exact step_zero
    have b : step (step (step n)) = 0 := by rw [a]; exact step_zero
    exact h3 ▸ b)
  have hy2 : step (step n) ≠ 0 := fun h => hn0 (by
    have b : step (step (step n)) = 0 := by rw [h]; exact step_zero
    exact h3 ▸ b)
  have nd1 : numd (step n) = numd n := by
    have a : numd (step n) ≤ numd n := numd_step_le n
    have b : numd (step (step n)) ≤ numd (step n) := numd_step_le (step n)
    have c : numd (step (step (step n))) ≤ numd (step (step n)) :=
      numd_step_le (step (step n))
    rw [h3] at c
    omega
  have nd2 : numd (step (step n)) = numd n := by
    have a : numd (step n) ≤ numd n := numd_step_le n
    have b : numd (step (step n)) ≤ numd (step n) := numd_step_le (step n)
    have c : numd (step (step (step n))) ≤ numd (step (step n)) :=
      numd_step_le (step (step n))
    rw [h3] at c
    omega
  exact killallW n (step n) (step (step n)) (numd n)
    hn0 hy1 hy2 rfl rfl h3 rfl nd1 nd2
end Dev

theorem OMA.solution : type_of% @OMA.S_oeis_a072141.main := ⟨3, by norm_num, fun n h => Dev.no3 n h⟩
