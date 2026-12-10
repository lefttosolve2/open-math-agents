import OMAStatements.S_oeis_a093681
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace A093681

open OMA.S_oeis_a093681

private def q0 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 3 * q0 (n / 2) + n % 2
termination_by n
decreasing_by omega

@[simp] private theorem q1 : q0 0 = 0 := by
  rw [q0]
  simp

private theorem q2 (n : ℕ) :
    q0 n = 3 * q0 (n / 2) + n % 2 := by
  by_cases h : n = 0
  · subst n
    simp
  · rw [q0]
    simp [h]

private theorem q3 (n : ℕ) : q0 (2 * n) = 3 * q0 n := by
  rw [q2 (2 * n)]
  have hd : 2 * n / 2 = n := by omega
  have hm : 2 * n % 2 = 0 := by omega
  rw [hd, hm, Nat.add_zero]

private theorem q4 (n : ℕ) :
    q0 (2 * n + 1) = 3 * q0 n + 1 := by
  rw [q2 (2 * n + 1)]
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 = 1 := by omega
  rw [hd, hm]

private theorem q5 {n : ℕ} (hn : 0 < n) :
    (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : n ≠ 0)]
  simp [Nat.prime_two, add_comm]

private def gap (n : ℕ) : ℕ := (3 ^ (n.factorization 2) + 1) / 2

private theorem q6 (n : ℕ) : 2 * gap n = 3 ^ (n.factorization 2) + 1 := by
  have hd : Odd (3 ^ (n.factorization 2) : ℕ) := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨k, hk⟩ := hd
  unfold gap
  omega

private theorem q7 (n : ℕ) (hn : 0 < n) :
    q0 n = q0 (n - 1) + gap n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh : n / 2 < n := by omega
    by_cases h : n % 2 = 0
    · let j := n / 2
      have hj : 0 < j := by dsimp [j]; omega
      have hEq : n = 2 * j := by dsimp [j]; omega
      have hPrev : n - 1 = 2 * (j - 1) + 1 := by omega
      have hStep := ih j hh hj
      have hGap := q6 (2 * j)
      have hGapJ := q6 j
      rw [q5 hj, pow_succ] at hGap
      rw [hPrev, q4, hEq, q3, hStep]
      omega
    · let j := n / 2
      have hEq : n = 2 * j + 1 := by dsimp [j]; omega
      have hPrev : n - 1 = 2 * j := by omega
      have hNot : ¬ 2 ∣ n := by omega
      rw [hPrev, q3, hEq, q4]
      have hg : gap n = 1 := by simp [gap, Nat.factorization_eq_zero_of_not_dvd hNot]
      rw [← hEq, hg]

private theorem q8 : StrictMono q0 := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := q7 (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  have hg := q6 (n + 1)
  change q0 n < q0 (n + 1)
  rw [h]
  apply Nat.lt_add_of_pos_right
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz] at hg
  simp at hg

private theorem q9 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, gap k) = q0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) :=
      Finset.insert_Icc_right_eq_Icc_succ (show 1 ≤ n + 1 by omega)
    rw [← hs, Finset.sum_insert]
    · rw [ih, q7 (n + 1) (by omega)]
      simp [add_comm]
    · simp

private def qa (i : Fin 16) : ℕ :=
  [0, 27, 28, 30, 31, 36, 37, 39, 40, 55, 57, 58, 63, 64, 66, 67].getD i 0

private theorem qb : ∀ i : Fin 16, qa i < 81 := by decide

private theorem qc : StrictMono qa := by
  change ∀ a b : Fin 16, a < b → qa a < qa b
  decide

private theorem qd :
    ∀ i j k : Fin 16, (2 * qa j) % 81 = (qa i + qa k) % 81 →
      i = j ∧ j = k := by decide

private def qe (r : ℕ) : Prop := ∃ i : Fin 16, qa i = r

set_option maxRecDepth 8192 in
private theorem qf :
    ∀ r : Fin 81, ¬ qe r →
      ∃ i j : Fin 16, i < j ∧ (2 * qa j - qa i) % 81 = r := by
  unfold qe
  decide

private theorem qg :
    ∀ r : Fin 81, 27 < r.val → ¬ qe r →
      ∃ i j : Fin 16, i < j ∧ 2 * qa j - qa i = r := by
  unfold qe
  decide

private def idx (n : ℕ) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩

private def qh (n : ℕ) : ℕ := 81 * q0 (n / 16) + qa (idx n) + 1

private theorem qi (q : ℕ) (r : Fin 16) :
    qh (16 * q + r) = 81 * q0 q + qa r + 1 := by
  have hdiv : (16 * q + r.val) / 16 = q := by omega
  have hmod : idx (16 * q + r.val) = r := by
    apply Fin.ext
    simp only [idx]
    omega
  simp [qh, hdiv, hmod]

private theorem qj : StrictMono qh := by
  intro n m h
  unfold qh
  by_cases hEq : n / 16 = m / 16
  · have hr : idx n < idx m := by
      change n % 16 < m % 16
      omega
    have hh := qc hr
    rw [hEq]
    omega
  · have hd : n / 16 < m / 16 := by omega
    have ht := q8 hd
    have hr := qb (idx n)
    omega

private theorem qk (a b c : ℕ) (h : 2 * q0 b = q0 a + q0 c) :
    a = b ∧ b = c := by
  by_cases hz : a + b + c = 0
  · omega
  have ha := q2 a
  have hb := q2 b
  have hc := q2 c
  have hd : a % 2 = b % 2 ∧ b % 2 = c % 2 := by
    have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hc' : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rw [hb, ha, hc] at h
    rcases ha' with h₁ | h₁ <;> rcases hb' with h₂ | h₂ <;>
      rcases hc' with h₃ | h₃ <;> omega
  have he : 2 * q0 (b / 2) = q0 (a / 2) + q0 (c / 2) := by omega
  have hs := qk (a / 2) (b / 2) (c / 2) he
  omega
termination_by a + b + c
decreasing_by omega

private theorem ql (a b c : ℕ)
    (h : 2 * qh b = qh a + qh c) : a = b ∧ b = c := by
  unfold qh at h
  have hre : (2 * qa (idx b)) % 81 = (qa (idx a) + qa (idx c)) % 81 := by
    omega
  obtain ⟨hab, hbc⟩ := qd _ _ _ hre
  rw [hab, hbc] at h
  have hqe : 2 * q0 (b / 16) = q0 (a / 16) + q0 (c / 16) := by omega
  obtain ⟨ha, hb⟩ := qk _ _ _ hqe
  have hA := congrArg Fin.val hab
  have hB := congrArg Fin.val hbc
  change a % 16 = b % 16 at hA
  change b % 16 = c % 16 at hB
  omega

private theorem qm (q : ℕ) :
    ∃ a b : ℕ, q0 a ≤ q0 b ∧ q0 b ≤ q ∧
      2 * q0 b = q0 a + q := by
  by_cases hq : q = 0
  · subst q
    exact ⟨0, 0, by simp⟩
  obtain ⟨a, b, hab, hb, h⟩ := qm (q / 3)
  have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · refine ⟨2 * a, 2 * b, ?_⟩
    rw [q3, q3]
    omega
  · refine ⟨2 * a + 1, 2 * b + 1, ?_⟩
    rw [q4, q4]
    omega
  · refine ⟨2 * a, 2 * b + 1, ?_⟩
    rw [q3, q4]
    omega
termination_by q
decreasing_by omega

private theorem qn (m : ℕ) (hm : 28 < m)
    (hout : ∀ n, qh n ≠ m) :
    ∃ a b : ℕ, qh a < qh b ∧ qh b < m ∧
      2 * qh b = qh a + m := by
  let q := (m - 1) / 81
  let r := (m - 1) % 81
  have hmr : m = 81 * q + r + 1 := by dsimp [q, r]; omega
  have hr : r < 81 := Nat.mod_lt _ (by decide)
  by_cases hIn : qe r
  · obtain ⟨i, hi⟩ := hIn
    obtain ⟨a, b, hab, hbound, hEq⟩ := qm q
    have he : q0 b ≠ q := by
      intro hq
      apply hout (16 * b + i)
      rw [qi, hi, hq, ← hmr]
    refine ⟨16 * a + i, 16 * b + i, ?_⟩
    rw [qi, qi, hi, hmr]
    omega
  · let z : Fin 81 := ⟨r, hr⟩
    obtain ⟨i, j, hij, hmod, hcarry⟩ :
        ∃ i j : Fin 16, i < j ∧ (2 * qa j - qa i) % 81 = r ∧
          (2 * qa j - qa i) / 81 ≤ q := by
      by_cases hq : q = 0
      · obtain ⟨i, j, hij, h⟩ := qg z (by change 27 < r; omega) hIn
        change 2 * qa j - qa i = r at h
        exact ⟨i, j, hij, by omega, by omega⟩
      · obtain ⟨i, j, hij, h⟩ := qf z hIn
        exact ⟨i, j, hij, h, by have H := qb j; omega⟩
    let carry := (2 * qa j - qa i) / 81
    obtain ⟨a, b, hab, hbound, hEq⟩ := qm (q - carry)
    have hOrder := qc hij
    have hRaw : 2 * qa j = qa i + 81 * carry + r := by
      dsimp [carry]
      omega
    refine ⟨16 * a + i, 16 * b + j, ?_⟩
    rw [qi, qi, hmr]
    omega

private theorem qo : qh 0 = 1 := by
  simp [qh, idx, qa]

private theorem qp : qh 1 = 28 := by
  simp [qh, idx, qa]

private theorem qq {n x : ℕ} (h : x ∈ (List.range n).map qh) :
    ∃ i < n, qh i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, hx⟩

private theorem qr {n i : ℕ} (hi : i < n) :
    qh i ∈ (List.range n).map qh :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem qs (n : ℕ) :
    ((List.range (n + 1)).map qh).getLastD 0 = qh n := by
  rw [List.range_succ, List.map_append]
  exact List.getLastD_concat

private theorem qt (n : ℕ) (hn : 1 ≤ n) :
    sInf {m : ℕ | qh n < m ∧
      ∀ x ∈ (List.range (n + 1)).map qh,
        ∀ y ∈ (List.range (n + 1)).map qh, x < y → 2 * y ≠ x + m}
      = qh (n + 1) := by
  let allowed := {m : ℕ | qh n < m ∧
    ∀ x ∈ (List.range (n + 1)).map qh,
      ∀ y ∈ (List.range (n + 1)).map qh, x < y → 2 * y ≠ x + m}
  change sInf allowed = qh (n + 1)
  have hmem : qh (n + 1) ∈ allowed := by
    refine ⟨qj (by omega), ?_⟩
    intro x hx y hy hxy hap
    obtain ⟨i, hi, rfl⟩ := qq hx
    obtain ⟨j, hj, rfl⟩ := qq hy
    obtain ⟨hij, _⟩ := ql i j (n + 1) hap
    omega
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hleast := Nat.sInf_mem (s := allowed) ⟨_, hmem⟩
  obtain ⟨hgt, hforbid⟩ := hleast
  by_contra! hlt
  have hseed : 28 ≤ qh n := by
    rw [← qp]
    exact qj.monotone hn
  have hout : ∀ i, qh i ≠ sInf allowed := by
    intro i hi
    have h1 : n < i := qj.lt_iff_lt.mp (hi ▸ hgt)
    have h2 : i < n + 1 := qj.lt_iff_lt.mp (hi ▸ hlt)
    omega
  obtain ⟨i, j, hij, hj, hap⟩ := qn (sInf allowed) (by omega) hout
  exact (hforbid _ (qr (qj.lt_iff_lt.mp (hij.trans (hj.trans hlt))))
    _ (qr (qj.lt_iff_lt.mp (hj.trans hlt))) hij) hap

private theorem qu : ∀ n : ℕ, prefixList n = (List.range n).map qh
  | 0 => rfl
  | 1 => by simp [prefixList, qo]
  | 2 => by
    change [1, 28] = [qh 0, qh 1]
    rw [qo, qp]
  | n + 3 => by
    rw [prefixList, qu (n + 2), qs (n + 1)]
    rw [qt (n + 1) (by omega), List.range_succ (n := n + 2), List.map_append]
    rfl

private theorem qv (q r : ℕ) (hr : r < 16) :
    q0 (16 * q + r) = 81 * q0 q + q0 r := by
  have h₁ : (16 * q + r) / 2 = 8 * q + r / 2 := by omega
  have h₂ : (8 * q + r / 2) / 2 = 4 * q + r / 4 := by omega
  have h₃ : (4 * q + r / 4) / 2 = 2 * q + r / 8 := by omega
  have h₄ : (2 * q + r / 8) / 2 = q := by omega
  have h₅ : (16 * q + r) % 2 = r % 2 := by omega
  have h₆ : (8 * q + r / 2) % 2 = r / 2 % 2 := by omega
  have h₇ : (4 * q + r / 4) % 2 = r / 4 % 2 := by omega
  have h₈ : (2 * q + r / 8) % 2 = r / 8 % 2 := by omega
  rw [q2 (16 * q + r), h₁, h₅,
    q2 (8 * q + r / 2), h₂, h₆,
    q2 (4 * q + r / 4), h₃, h₇,
    q2 (2 * q + r / 8), h₄, h₈]
  have d₁ := q2 r
  have d₂ := q2 (r / 2)
  have d₃ := q2 (r / 4)
  have d₄ := q2 (r / 8)
  have h₂' : r / 2 / 2 = r / 4 := by omega
  have h₃' : r / 4 / 2 = r / 8 := by omega
  have h₄' : r / 8 / 2 = 0 := by omega
  rw [h₂'] at d₂
  rw [h₃'] at d₃
  rw [h₄', q1] at d₄
  omega

private theorem qw :
    ∀ r : Fin 16, qa r + 1 = q0 r + f (r.val + 1) := by
  intro r
  fin_cases r <;> norm_num [qa, q0, f]

private theorem qx (n : ℕ) : qh n = q0 n + f (n + 1) := by
  have h : n = 16 * (n / 16) + n % 16 := by omega
  have hblock := qv (n / 16) (n % 16) (Nat.mod_lt _ (by decide))
  rw [← h] at hblock
  have hperiod : f ((idx n).val + 1) = f (n + 1) := by simp [f, idx]
  have hr := qw (idx n)
  rw [hperiod] at hr
  change qa (idx n) + 1 = q0 (n % 16) + f (n + 1) at hr
  exact calc
    qh n = 81 * q0 (n / 16) + qa (idx n) + 1 := rfl
    _ = q0 n + f (n + 1) := by omega

end A093681

open A093681 OMA.S_oeis_a093681 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093681.main := by
  intro n hn
  have h : n - 1 + 1 = n := by omega
  have hl := qs (n - 1)
  rw [h] at hl
  rw [a, qu, hl, qx, h]
  exact congrArg (· + f n) (q9 (n - 1)).symm
