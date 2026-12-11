import OMAStatements.S_mo_250782
import Mathlib.Tactic.Ring

open OMA.S_mo_250782

namespace OMA.P_mo_250782

-- Section A: Finite integer sums via natSum

def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => natSum m f + f m

lemma natSum_zero (f : Nat → Int) : natSum 0 f = 0 := rfl

lemma natSum_succ (m : Nat) (f : Nat → Int) :
    natSum (m + 1) f = natSum m f + f m := rfl

lemma natSum_succ_head (m : Nat) (f : Nat → Int) :
    natSum (m + 1) f = f 0 + natSum m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    rw [natSum_succ, ih, natSum_succ, Int.add_assoc]

lemma natSum_congr {m : Nat} {f g : Nat → Int} (h : ∀ i < m, f i = g i) :
    natSum m f = natSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

lemma natSum_eq_zero {m : Nat} {f : Nat → Int} (h : ∀ i < m, f i = 0) :
    natSum m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), Int.add_zero]

lemma natSum_add (m : Nat) (f g : Nat → Int) :
    natSum m (fun i => f i + g i) = natSum m f + natSum m g := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum, ih]
    ring

lemma natSum_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    c * natSum m f = natSum m (fun i => c * f i) := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum]
    rw [Int.mul_add, ih]

lemma natSum_mul_right (m : Nat) (f : Nat → Int) (c : Int) :
    natSum m f * c = natSum m (fun i => f i * c) := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum]
    rw [Int.add_mul, ih]

lemma natSum_unique {m k : Nat} {f : Nat → Int}
    (hk : k < m) (h0 : ∀ i < m, i ≠ k → f i = 0) :
    natSum m f = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      rw [natSum_succ, natSum_eq_zero (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
        Int.zero_add]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      rw [natSum_succ, ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
        h0 m (Nat.lt_succ_self m) (Ne.symm hkm), Int.add_zero]

lemma natSum_rev (m : Nat) (f : Nat → Int) :
    natSum m (fun i => f (m - 1 - i)) = natSum m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : natSum (m + 1) (fun i => f (m + 1 - 1 - i)) =
        natSum (m + 1) (fun i => f (m - i)) := by
      apply natSum_congr
      intro i _
      rfl
    rw [h1, natSum_succ_head]
    have h2 : natSum m (fun i => f (m - (i + 1))) = natSum m (fun i => f (m - 1 - i)) := by
      apply natSum_congr
      intro i _
      congr 1
      omega
    rw [h2, ih, natSum_succ, Int.add_comm, Nat.sub_zero]

lemma natSum_comm (a b : Nat) (f : Nat → Nat → Int) :
    natSum a (fun i => natSum b (fun j => f i j)) =
      natSum b (fun j => natSum a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [natSum]
    rw [natSum_eq_zero (fun _ _ => rfl)]
  | succ a ih =>
    rw [natSum_succ, ih, ← natSum_add]
    apply natSum_congr
    intro j _
    rfl

lemma natSum_split_add (a b : Nat) (f : Nat → Int) :
    natSum (a + b) f = natSum a f + natSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [natSum]
  | succ b ih =>
    rw [← Nat.add_assoc, natSum_succ, ih, natSum_succ, Int.add_assoc]

lemma natSum_trunc {m i : Nat} (hi : i < m) (f : Nat → Int) :
    natSum m (fun j => if j ≤ i then f j else 0) = natSum (i + 1) f := by
  have hm : m = (i + 1) + (m - (i + 1)) := by omega
  rw [hm, natSum_split_add]
  have h1 : natSum (i + 1) (fun j => if j ≤ i then f j else 0) = natSum (i + 1) f := by
    apply natSum_congr
    intro j hj
    rw [if_pos (Nat.lt_succ_iff.mp hj)]
  have h2 : natSum (m - (i + 1)) (fun j => if i + 1 + j ≤ i then f (i + 1 + j) else 0) = 0 := by
    apply natSum_eq_zero
    intro j _
    rw [if_neg (by omega)]
  rw [h1, h2, Int.add_zero]

lemma natSum_tri_swap (k : Nat) (F : Nat → Nat → Nat → Int) :
    natSum (k + 1) (fun i => natSum (i + 1) (fun j => F j (i - j) (k - i))) =
      natSum (k + 1) (fun j => natSum (k - j + 1) (fun t => F j t (k - j - t))) := by
  have h1 : natSum (k + 1) (fun i => natSum (i + 1) (fun j => F j (i - j) (k - i))) =
      natSum (k + 1) (fun i => natSum (k + 1) (fun j => if j ≤ i then F j (i - j) (k - i) else 0)) := by
    apply natSum_congr
    intro i hi
    exact (natSum_trunc hi (fun j => F j (i - j) (k - i))).symm
  rw [h1, natSum_comm]
  apply natSum_congr
  intro j hj
  have hk : k + 1 = j + (k - j + 1) := by omega
  conv_lhs => rw [hk, natSum_split_add]
  have hz : natSum j (fun i => if j ≤ i then F j (i - j) (k - i) else 0) = 0 := by
    apply natSum_eq_zero
    intro i hi
    rw [if_neg (by omega)]
  rw [hz, Int.zero_add]
  apply natSum_congr
  intro t _
  rw [if_pos (by omega)]
  congr 1 <;> omega

lemma finSumInt_succ_last {m : Nat} (f : Fin (m + 1) → Int) :
    finSumInt f = finSumInt (fun i : Fin m => f i.castSucc) + f (Fin.last m) := by
  unfold finSumInt
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil]

lemma finSumInt_eq_natSum {m : Nat} (f : Fin m → Int) :
    finSumInt f = natSum m (fun i => if h : i < m then f ⟨i, h⟩ else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finSumInt_succ_last, ih]
    simp only [natSum, Nat.lt_succ_self, ↓reduceDIte, Fin.last]
    congr 1
    apply natSum_congr
    intro i hi
    simp only [hi, ↓reduceDIte, Nat.lt_succ_of_lt hi, Fin.castSucc]
    rfl

-- Section B: ChowClass coefficient interface and ring laws

def coeff {n : Nat} (α : ChowClass n) (i : Nat) : Int :=
  if h : i ≤ n then α ⟨i, Nat.lt_succ_of_le h⟩ else 0

lemma chow_ext {n : Nat} {α β : ChowClass n} (h : ∀ i ≤ n, coeff α i = coeff β i) :
    α = β := by
  funext ⟨i, hi⟩
  have hle : i ≤ n := Nat.lt_succ_iff.mp hi
  have := h i hle
  simp only [coeff, hle, ↓reduceDIte] at this
  exact this

lemma coeff_of_lt {n : Nat} (α : ChowClass n) {i : Nat} (hi : i ≤ n) :
    coeff α i = α ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp only [coeff, hi, ↓reduceDIte]

lemma coeff_chowZero (n i : Nat) : coeff (chowZero n) i = 0 := by
  unfold coeff chowZero
  split <;> rfl

lemma coeff_chowOne (n i : Nat) : coeff (chowOne n) i = if i = 0 then 1 else 0 := by
  unfold coeff chowOne
  split
  · rfl
  · next h =>
    have hne : i ≠ 0 := by omega
    simp [hne]

lemma coeff_chowH (n i : Nat) :
    coeff (chowH n) i = if i = 1 ∧ 1 ≤ n then 1 else 0 := by
  unfold coeff chowH
  split
  · next h =>
    by_cases hi1 : i = 1
    · subst hi1
      simp [h]
    · simp [hi1]
  · next h =>
    have hne : ¬ (i = 1 ∧ 1 ≤ n) := by omega
    simp [hne]

lemma coeff_chowAdd {n : Nat} (α β : ChowClass n) (i : Nat) :
    coeff (chowAdd α β) i = coeff α i + coeff β i := by
  unfold coeff chowAdd
  split <;> simp

lemma coeff_chowSub {n : Nat} (α β : ChowClass n) (i : Nat) :
    coeff (chowSub α β) i = coeff α i - coeff β i := by
  unfold coeff chowSub
  split <;> simp

lemma coeff_chowSmul {n : Nat} (c : Int) (α : ChowClass n) (i : Nat) :
    coeff (chowSmul c α) i = c * coeff α i := by
  unfold coeff chowSmul
  split <;> simp

lemma chowAdd_comm {n : Nat} (α β : ChowClass n) :
    chowAdd α β = chowAdd β α := by
  apply chow_ext
  intro i _
  rw [coeff_chowAdd, coeff_chowAdd, Int.add_comm]

lemma coeff_chowMul {n : Nat} (α β : ChowClass n) {k : Nat} (hk : k ≤ n) :
    coeff (chowMul α β) k = natSum (k + 1) (fun j => coeff α j * coeff β (k - j)) := by
  rw [coeff_of_lt _ hk]
  unfold chowMul
  rw [finSumInt_eq_natSum]
  apply natSum_congr
  intro j hj
  simp only [hj, ↓reduceDIte]
  have hjle : j ≤ n := by omega
  have hkjl : k - j ≤ n := by omega
  rw [coeff_of_lt α hjle, coeff_of_lt β hkjl]

lemma chowMul_comm {n : Nat} (α β : ChowClass n) :
    chowMul α β = chowMul β α := by
  apply chow_ext
  intro k hk
  rw [coeff_chowMul α β hk, coeff_chowMul β α hk, ← natSum_rev (k + 1)]
  apply natSum_congr
  intro j hj
  have hsub : k - (k + 1 - 1 - j) = j := by omega
  have hsub2 : k + 1 - 1 - j = k - j := by omega
  rw [hsub, hsub2, Int.mul_comm]

lemma chowMul_assoc {n : Nat} (α β γ : ChowClass n) :
    chowMul (chowMul α β) γ = chowMul α (chowMul β γ) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowMul (chowMul α β) γ hk, coeff_chowMul α (chowMul β γ) hk]
  have hL : natSum (k + 1) (fun i => coeff (chowMul α β) i * coeff γ (k - i)) =
      natSum (k + 1) (fun i => natSum (i + 1) (fun j => coeff α j * coeff β (i - j) * coeff γ (k - i))) := by
    apply natSum_congr
    intro i hi
    have hin : i ≤ n := by omega
    rw [coeff_chowMul α β hin, natSum_mul_right]
  have hR : natSum (k + 1) (fun j => coeff α j * coeff (chowMul β γ) (k - j)) =
      natSum (k + 1) (fun j => natSum (k - j + 1) (fun t => coeff α j * coeff β t * coeff γ (k - j - t))) := by
    apply natSum_congr
    intro j hj
    have hkn : k - j ≤ n := by omega
    rw [coeff_chowMul β γ hkn, natSum_mul_left]
    apply natSum_congr
    intro t _
    rw [Int.mul_assoc]
  rw [hL, hR]
  exact natSum_tri_swap k (fun a b c => coeff α a * coeff β b * coeff γ c)

lemma chowMul_one {n : Nat} (α : ChowClass n) :
    chowMul α (chowOne n) = α := by
  apply chow_ext
  intro k hk
  rw [coeff_chowMul α (chowOne n) hk]
  have huniq : natSum (k + 1) (fun j => coeff α j * coeff (chowOne n) (k - j)) =
      coeff α k * coeff (chowOne n) (k - k) := by
    apply natSum_unique (Nat.lt_succ_self k)
    intro j hj hne
    rw [coeff_chowOne]
    have hsub : k - j ≠ 0 := by omega
    simp [hsub]
  rw [huniq, Nat.sub_self, coeff_chowOne]
  simp

lemma chowOne_mul {n : Nat} (α : ChowClass n) :
    chowMul (chowOne n) α = α := by
  rw [chowMul_comm, chowMul_one]

lemma chowMul_add_left {n : Nat} (α β γ : ChowClass n) :
    chowMul (chowAdd α β) γ = chowAdd (chowMul α γ) (chowMul β γ) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowAdd, coeff_chowMul _ _ hk, coeff_chowMul _ _ hk, coeff_chowMul _ _ hk, ← natSum_add]
  apply natSum_congr
  intro j _
  rw [coeff_chowAdd, Int.add_mul]

lemma chowMul_add_right {n : Nat} (α β γ : ChowClass n) :
    chowMul α (chowAdd β γ) = chowAdd (chowMul α β) (chowMul α γ) := by
  rw [chowMul_comm α, chowMul_add_left, chowMul_comm β, chowMul_comm γ]

lemma chowMul_smul_left {n : Nat} (c : Int) (α β : ChowClass n) :
    chowMul (chowSmul c α) β = chowSmul c (chowMul α β) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSmul, coeff_chowMul _ _ hk, coeff_chowMul _ _ hk, natSum_mul_left]
  apply natSum_congr
  intro j _
  rw [coeff_chowSmul, Int.mul_assoc]

lemma chowMul_smul_right {n : Nat} (c : Int) (α β : ChowClass n) :
    chowMul α (chowSmul c β) = chowSmul c (chowMul α β) := by
  rw [chowMul_comm, chowMul_smul_left, chowMul_comm]

lemma chowPow_add {n : Nat} (α : ChowClass n) (a b : Nat) :
    chowPow α (a + b) = chowMul (chowPow α a) (chowPow α b) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, chowPow]
    rw [chowOne_mul]
  | succ a ih =>
    rw [Nat.succ_add, chowPow, ih, chowPow, chowMul_assoc]

lemma chowPow_mul {n : Nat} (α β : ChowClass n) (k : Nat) :
    chowPow (chowMul α β) k = chowMul (chowPow α k) (chowPow β k) := by
  induction k with
  | zero =>
    simp only [chowPow]
    rw [chowMul_one]
  | succ k ih =>
    rw [chowPow, ih, chowPow, chowPow]
    rw [chowMul_assoc α β, ← chowMul_assoc β (chowPow α k), chowMul_comm β (chowPow α k),
      chowMul_assoc (chowPow α k) β, ← chowMul_assoc α (chowPow α k)]

lemma chowPow_smul_H (n : Nat) (c : Int) (j k : Nat) (hk : k ≤ n) :
    coeff (chowPow (chowSmul c (chowH n)) j) k = if k = j then c ^ j else 0 := by
  induction j generalizing k with
  | zero =>
    rw [chowPow, coeff_chowOne]
    split <;> simp [*]
  | succ j ih =>
    rw [chowPow, coeff_chowMul _ _ hk]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [natSum, Nat.zero_add, coeff_chowSmul, coeff_chowH]
      simp
    · have h1lt : 1 < k + 1 := by omega
      have h1n : 1 ≤ n := by omega
      have huniq : natSum (k + 1)
          (fun i => coeff (chowSmul c (chowH n)) i * coeff (chowPow (chowSmul c (chowH n)) j) (k - i)) =
          coeff (chowSmul c (chowH n)) 1 * coeff (chowPow (chowSmul c (chowH n)) j) (k - 1) := by
        apply natSum_unique h1lt
        intro i _ hne
        rw [coeff_chowSmul, coeff_chowH]
        simp [hne]
      rw [huniq, coeff_chowSmul, coeff_chowH, if_pos ⟨rfl, h1n⟩, ih (k - 1) (by omega)]
      by_cases hkj : k = j + 1
      · subst hkj
        simp [Int.pow_succ, Int.mul_comm]
      · have hkm : k - 1 ≠ j := by omega
        simp [hkj, hkm]

lemma coeff_chowLinearInv (n : Nat) (d : Int) {k : Nat} (hk : k ≤ n) :
    coeff (chowLinearInv n d) k = (-d) ^ k := by
  have hnegR : chowSub (chowOne n) (chowAdd (chowOne n) (chowSmul d (chowH n))) =
      chowSmul (-d) (chowH n) := by
    apply chow_ext
    intro i _
    rw [coeff_chowSub, coeff_chowAdd, coeff_chowOne, coeff_chowSmul, coeff_chowSmul]
    ring
  unfold chowLinearInv chowUnitInv
  dsimp only
  rw [hnegR]
  rw [coeff_of_lt (fun k => finSumInt (m := n + 1) (fun j => chowPow (chowSmul (-d) (chowH n)) j.1 k) : ChowClass n) hk,
    finSumInt_eq_natSum]
  have hcongr : natSum (n + 1)
      (fun j => if h : j < n + 1 then chowPow (chowSmul (-d) (chowH n)) j ⟨k, Nat.lt_succ_of_le hk⟩ else 0) =
      natSum (n + 1) (fun j => if k = j then (-d) ^ j else 0) := by
    apply natSum_congr
    intro j hj
    rw [dif_pos hj, ← coeff_of_lt (chowPow (chowSmul (-d) (chowH n)) j) hk, chowPow_smul_H n (-d) j k hk]
  rw [hcongr]
  have hkn : k < n + 1 := Nat.lt_succ_of_le hk
  rw [natSum_unique hkn (fun j _ hne => if_neg (Ne.symm hne)), if_pos rfl]

lemma linear_mul_linearInv (n : Nat) (d : Int) :
    chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n := by
  apply chow_ext
  intro k hk
  rw [coeff_chowMul _ _ hk, coeff_chowOne]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [natSum, Nat.zero_add, Int.zero_add, coeff_chowAdd, coeff_chowOne, coeff_chowSmul,
      coeff_chowH, coeff_chowLinearInv n d (Nat.zero_le n)]
    simp
  · have h1n : 1 ≤ n := by omega
    rw [natSum_succ_head, coeff_chowAdd, coeff_chowOne, coeff_chowSmul, coeff_chowH,
      if_pos rfl, if_neg (by omega : ¬ (0 = 1 ∧ 1 ≤ n)), Int.mul_zero, Int.add_zero, Int.one_mul,
      Nat.sub_zero, coeff_chowLinearInv n d hk]
    have hrest : natSum k
        (fun i => coeff (chowAdd (chowOne n) (chowSmul d (chowH n))) (i + 1) *
          coeff (chowLinearInv n d) (k - (i + 1))) =
        coeff (chowAdd (chowOne n) (chowSmul d (chowH n))) 1 *
          coeff (chowLinearInv n d) (k - 1) := by
      apply natSum_unique (by omega : 0 < k)
      intro i _ hne
      rw [coeff_chowAdd, coeff_chowOne, coeff_chowSmul, coeff_chowH]
      have h0 : i + 1 ≠ 0 := by omega
      have h1 : ¬ (i + 1 = 1 ∧ 1 ≤ n) := by omega
      rw [if_neg h0, if_neg h1]
      simp
    rw [hrest, coeff_chowAdd, coeff_chowOne, coeff_chowSmul, coeff_chowH,
      if_neg (by omega : (1 : Nat) ≠ 0), if_pos ⟨rfl, h1n⟩, Int.zero_add, Int.mul_one,
      coeff_chowLinearInv n d (by omega : k - 1 ≤ n)]
    have hkpow : (-d) ^ k = (-d) ^ (k - 1) * (-d) := by
      have hkeq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hkeq, Int.pow_succ]
    rw [hkpow, if_neg hk0]
    ring

-- Section C: Substitution and Aluffi's twist operator

def chowSubst (n : Nat) (v α : ChowClass n) : ChowClass n :=
  fun k => finSumInt (m := n + 1) (fun j => α j * chowPow v j k)

lemma coeff_chowSubst (n : Nat) (v α : ChowClass n) {k : Nat} (hk : k ≤ n) :
    coeff (chowSubst n v α) k =
      natSum (n + 1) (fun j => coeff α j * coeff (chowPow v j) k) := by
  rw [coeff_of_lt _ hk]
  unfold chowSubst
  rw [finSumInt_eq_natSum]
  apply natSum_congr
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
  rw [dif_pos hj, coeff_of_lt α hjn, coeff_of_lt (chowPow v j) hk]

lemma chowPow_zero_of_lt {n : Nat} {v : ChowClass n} (hv0 : coeff v 0 = 0) :
    ∀ (m k : Nat), k ≤ n → k < m → coeff (chowPow v m) k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k _ hlt
    omega
  | succ m ih =>
    intro k hk hlt
    rw [chowPow, coeff_chowMul _ _ hk]
    apply natSum_eq_zero
    intro t _
    by_cases ht0 : t = 0
    · subst ht0
      rw [hv0, Int.zero_mul]
    · have hkm : k - t < m := by omega
      rw [ih (k - t) (by omega) hkm, Int.mul_zero]

lemma chowSubst_one {n : Nat} (v : ChowClass n) :
    chowSubst n v (chowOne n) = chowOne n := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSubst n v (chowOne n) hk]
  have huniq : natSum (n + 1) (fun j => coeff (chowOne n) j * coeff (chowPow v j) k) =
      coeff (chowOne n) 0 * coeff (chowPow v 0) k := by
    apply natSum_unique (Nat.zero_lt_succ n)
    intro j _ hne
    rw [coeff_chowOne, if_neg hne, Int.zero_mul]
  rw [huniq, coeff_chowOne, if_pos rfl, Int.one_mul, chowPow]

lemma chowSubst_H {n : Nat} {v : ChowClass n} (hv0 : coeff v 0 = 0) :
    chowSubst n v (chowH n) = v := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSubst n v (chowH n) hk]
  cases n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [natSum, Nat.zero_add, Int.zero_add, coeff_chowH]
    simp [hv0]
  | succ m =>
    have h1lt : 1 < m + 2 := by omega
    have h1le : 1 ≤ m + 1 := by omega
    have huniq : natSum (m + 2) (fun j => coeff (chowH (m + 1)) j * coeff (chowPow v j) k) =
        coeff (chowH (m + 1)) 1 * coeff (chowPow v 1) k := by
      apply natSum_unique h1lt
      intro j _ hne
      rw [coeff_chowH, if_neg (by omega), Int.zero_mul]
    rw [huniq, coeff_chowH, if_pos ⟨rfl, h1le⟩, Int.one_mul, chowPow, chowPow, chowMul_one]

lemma chowSubst_add {n : Nat} (v α β : ChowClass n) :
    chowSubst n v (chowAdd α β) = chowAdd (chowSubst n v α) (chowSubst n v β) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowAdd, coeff_chowSubst n v _ hk, coeff_chowSubst n v _ hk, coeff_chowSubst n v _ hk,
    ← natSum_add]
  apply natSum_congr
  intro j _
  rw [coeff_chowAdd, Int.add_mul]

lemma chowSubst_smul {n : Nat} (v : ChowClass n) (c : Int) (α : ChowClass n) :
    chowSubst n v (chowSmul c α) = chowSmul c (chowSubst n v α) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSmul, coeff_chowSubst n v _ hk, coeff_chowSubst n v _ hk, natSum_mul_left]
  apply natSum_congr
  intro j _
  rw [coeff_chowSmul, Int.mul_assoc]

lemma chowSubst_mul {n : Nat} {v : ChowClass n} (hv0 : coeff v 0 = 0) (α β : ChowClass n) :
    chowSubst n v (chowMul α β) = chowMul (chowSubst n v α) (chowSubst n v β) := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSubst n v (chowMul α β) hk, coeff_chowMul _ _ hk]
  have hL1 : natSum (n + 1) (fun m => coeff (chowMul α β) m * coeff (chowPow v m) k) =
      natSum (n + 1) (fun m => natSum (m + 1)
        (fun i => coeff α i * coeff β (m - i) * coeff (chowPow v m) k)) := by
    apply natSum_congr
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
    rw [coeff_chowMul α β hmn, natSum_mul_right]
  have hL2 : natSum (n + 1) (fun m => natSum (m + 1)
        (fun i => coeff α i * coeff β (m - i) * coeff (chowPow v m) k)) =
      natSum (n + 1) (fun m => natSum (n + 1)
        (fun i => if i ≤ m then coeff α i * coeff β (m - i) * coeff (chowPow v m) k else 0)) := by
    apply natSum_congr
    intro m hm
    exact (natSum_trunc hm _).symm
  rw [hL1, hL2, natSum_comm]
  have hR1 : natSum (k + 1) (fun t => coeff (chowSubst n v α) t * coeff (chowSubst n v β) (k - t)) =
      natSum (n + 1) (fun i => natSum (n + 1)
        (fun j => coeff α i * coeff β j * coeff (chowPow v (i + j)) k)) := by
    have h0 : natSum (k + 1) (fun t => coeff (chowSubst n v α) t * coeff (chowSubst n v β) (k - t)) =
        natSum (k + 1) (fun t => natSum (n + 1) (fun i => natSum (n + 1)
          (fun j => coeff α i * coeff β j * (coeff (chowPow v i) t * coeff (chowPow v j) (k - t))))) := by
      apply natSum_congr
      intro t ht
      have htn : t ≤ n := by omega
      have hkn : k - t ≤ n := by omega
      rw [coeff_chowSubst n v α htn, coeff_chowSubst n v β hkn, natSum_mul_right]
      apply natSum_congr
      intro i _
      rw [natSum_mul_left]
      apply natSum_congr
      intro j _
      ring
    rw [h0, natSum_comm]
    apply natSum_congr
    intro i _
    rw [natSum_comm]
    apply natSum_congr
    intro j _
    rw [← natSum_mul_left, ← coeff_chowMul (chowPow v i) (chowPow v j) hk, ← chowPow_add]
  rw [hR1]
  apply natSum_congr
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp hi
  have hn : n + 1 = i + (n - i + 1) := by omega
  conv_lhs => rw [hn, natSum_split_add]
  have hz : natSum i (fun m => if i ≤ m then coeff α i * coeff β (m - i) * coeff (chowPow v m) k else 0) = 0 := by
    apply natSum_eq_zero
    intro m hm
    rw [if_neg (by omega)]
  rw [hz, Int.zero_add]
  have hL3 : natSum (n - i + 1)
      (fun j => if i ≤ i + j then coeff α i * coeff β (i + j - i) * coeff (chowPow v (i + j)) k else 0) =
      natSum (n - i + 1) (fun j => coeff α i * coeff β j * coeff (chowPow v (i + j)) k) := by
    apply natSum_congr
    intro j _
    rw [if_pos (Nat.le_add_right i j), Nat.add_sub_cancel_left]
  rw [hL3]
  have hR2 : natSum (n + 1) (fun j => coeff α i * coeff β j * coeff (chowPow v (i + j)) k) =
      natSum (n + 1) (fun j => if j ≤ n - i then coeff α i * coeff β j * coeff (chowPow v (i + j)) k else 0) := by
    apply natSum_congr
    intro j _
    split
    · rfl
    · next hnot =>
      have hgt : k < i + j := by omega
      rw [chowPow_zero_of_lt hv0 (i + j) k hk hgt, Int.mul_zero]
  rw [hR2, natSum_trunc (by omega : n - i < n + 1)]

lemma chowSubst_pow {n : Nat} {v2 : ChowClass n} (hv2 : coeff v2 0 = 0)
    (v1 : ChowClass n) (j : Nat) :
    chowSubst n v2 (chowPow v1 j) = chowPow (chowSubst n v2 v1) j := by
  induction j with
  | zero => exact chowSubst_one v2
  | succ j ih => rw [chowPow, chowSubst_mul hv2, ih, chowPow]

lemma chowSubst_comp {n : Nat} {v1 v2 : ChowClass n}
    (hv2 : coeff v2 0 = 0) (α : ChowClass n) :
    chowSubst n v2 (chowSubst n v1 α) = chowSubst n (chowSubst n v2 v1) α := by
  apply chow_ext
  intro k hk
  rw [coeff_chowSubst n v2 _ hk, coeff_chowSubst n _ α hk]
  have h1 : natSum (n + 1) (fun m => coeff (chowSubst n v1 α) m * coeff (chowPow v2 m) k) =
      natSum (n + 1) (fun m => natSum (n + 1)
        (fun j => coeff α j * (coeff (chowPow v1 j) m * coeff (chowPow v2 m) k))) := by
    apply natSum_congr
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
    rw [coeff_chowSubst n v1 α hmn, natSum_mul_right]
    apply natSum_congr
    intro j _
    rw [Int.mul_assoc]
  rw [h1, natSum_comm]
  apply natSum_congr
  intro j _
  rw [← natSum_mul_left, ← coeff_chowSubst n v2 (chowPow v1 j) hk, chowSubst_pow hv2]

def twistGen (n : Nat) (d : Int) : ChowClass n :=
  chowMul (chowH n) (chowLinearInv n d)

lemma coeff_twistGen_zero (n : Nat) (d : Int) :
    coeff (twistGen n d) 0 = 0 := by
  unfold twistGen
  rw [coeff_chowMul _ _ (Nat.zero_le n)]
  simp [natSum, coeff_chowH]

lemma chowTwist_eq_subst (n : Nat) (d : Int) (α : ChowClass n) :
    chowTwist n d α = chowSubst n (twistGen n d) α := rfl

lemma chowTwist_zero (n : Nat) (α : ChowClass n) :
    chowTwist n 0 α = α := by
  rw [chowTwist_eq_subst]
  have hgen : twistGen n 0 = chowH n := by
    unfold twistGen
    have hinv : chowLinearInv n 0 = chowOne n := by
      have h := linear_mul_linearInv n 0
      have hL : chowAdd (chowOne n) (chowSmul 0 (chowH n)) = chowOne n := by
        apply chow_ext
        intro i _
        rw [coeff_chowAdd, coeff_chowSmul, Int.zero_mul, Int.add_zero]
      rw [hL, chowOne_mul] at h
      exact h
    rw [hinv, chowMul_one]
  rw [hgen]
  apply chow_ext
  intro k hk
  rw [coeff_chowSubst n (chowH n) α hk]
  have hpow : ∀ j, coeff (chowPow (chowH n) j) k = if k = j then 1 else 0 := by
    intro j
    have h1 : chowH n = chowSmul 1 (chowH n) := by
      apply chow_ext
      intro i _
      rw [coeff_chowSmul, Int.one_mul]
    rw [h1, chowPow_smul_H n 1 j k hk]
    split
    · simp
    · rfl
  have hcongr : natSum (n + 1) (fun j => coeff α j * coeff (chowPow (chowH n) j) k) =
      natSum (n + 1) (fun j => if j = k then coeff α j else 0) := by
    apply natSum_congr
    intro j _
    rw [hpow j]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [hcongr, natSum_unique (Nat.lt_succ_of_le hk) (fun j _ hne => if_neg hne), if_pos rfl]

lemma twistGen_mul_linear (n : Nat) (d : Int) :
    chowMul (twistGen n d) (chowAdd (chowOne n) (chowSmul d (chowH n))) = chowH n := by
  unfold twistGen
  rw [chowMul_assoc, chowMul_comm (chowLinearInv n d), linear_mul_linearInv, chowMul_one]

lemma chowTwist_comp (n : Nat) (d1 d2 : Int) (α : ChowClass n) :
    chowTwist n d2 (chowTwist n d1 α) = chowTwist n (d1 + d2) α := by
  rw [chowTwist_eq_subst, chowTwist_eq_subst, chowTwist_eq_subst,
    chowSubst_comp (coeff_twistGen_zero n d2)]
  congr 1
  have h1 := congrArg (chowSubst n (twistGen n d2)) (twistGen_mul_linear n d1)
  rw [chowSubst_mul (coeff_twistGen_zero n d2), chowSubst_add, chowSubst_one, chowSubst_smul,
    chowSubst_H (coeff_twistGen_zero n d2)] at h1
  have h2 := congrArg (chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n)))) h1
  rw [← chowMul_assoc, chowMul_comm (chowAdd (chowOne n) (chowSmul d2 (chowH n)))
      (chowSubst n (twistGen n d2) (twistGen n d1)), chowMul_assoc] at h2
  have hL : chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n)))
      (chowAdd (chowOne n) (chowSmul d1 (twistGen n d2))) =
      chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n)) := by
    rw [chowMul_add_right, chowMul_one, chowMul_smul_right,
      chowMul_comm _ (twistGen n d2), twistGen_mul_linear]
    apply chow_ext
    intro i _
    rw [coeff_chowAdd, coeff_chowAdd, coeff_chowAdd, coeff_chowSmul, coeff_chowSmul, coeff_chowSmul]
    ring
  have hR : chowMul (chowAdd (chowOne n) (chowSmul d2 (chowH n))) (twistGen n d2) = chowH n := by
    rw [chowMul_comm, twistGen_mul_linear]
  rw [hL, hR] at h2
  have h3 := congrArg (fun x => chowMul x (chowLinearInv n (d1 + d2))) h2
  rw [chowMul_assoc, linear_mul_linearInv, chowMul_one] at h3
  exact h3

lemma chowTwist_mul (n : Nat) (d : Int) (α β : ChowClass n) :
    chowTwist n d (chowMul α β) = chowMul (chowTwist n d α) (chowTwist n d β) :=
  chowSubst_mul (coeff_twistGen_zero n d) α β

-- Section D: Statements (3b), (5), (6), (7)

lemma coeff_segreHypersurface (n : Nat) (d : Int) {k : Nat} (hk : k ≤ n) :
    coeff (segreHypersurface n d) k = if k = 0 then 0 else d * (-d) ^ (k - 1) := by
  unfold segreHypersurface
  rw [coeff_chowMul _ _ hk]
  by_cases hk0 : k = 0
  · subst hk0
    simp [natSum, coeff_chowSmul, coeff_chowH]
  · have h1lt : 1 < k + 1 := by omega
    have h1n : 1 ≤ n := by omega
    have huniq : natSum (k + 1)
        (fun j => coeff (chowSmul d (chowH n)) j * coeff (chowLinearInv n d) (k - j)) =
        coeff (chowSmul d (chowH n)) 1 * coeff (chowLinearInv n d) (k - 1) := by
      apply natSum_unique h1lt
      intro j _ hne
      rw [coeff_chowSmul, coeff_chowH, if_neg (by omega), Int.mul_zero, Int.zero_mul]
    rw [huniq, coeff_chowSmul, coeff_chowH, if_pos ⟨rfl, h1n⟩, Int.mul_one,
      coeff_chowLinearInv n d (by omega : k - 1 ≤ n), if_neg hk0]

lemma part3b (n : Nat) (hn : 2 ≤ n) (d1 d2 : Int) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
      ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) ∧
    segreHypersurface n (d1 + d2) ≠
    naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2]) := by
  have h1n : 1 ≤ n := by omega
  have h2n : 2 ≤ n := hn
  have hs12 : coeff (segreCompleteInt n [d1, d2]) 2 = d1 * d2 := by
    simp only [segreCompleteInt, chowMul_one]
    rw [coeff_chowMul _ _ h2n]
    simp only [natSum, Nat.reduceAdd, Nat.sub_zero, Nat.sub_self,
      coeff_segreHypersurface n d1 (Nat.zero_le n),
      coeff_segreHypersurface n d1 h1n,
      coeff_segreHypersurface n d1 h2n,
      coeff_segreHypersurface n d2 (Nat.zero_le n),
      coeff_segreHypersurface n d2 h1n,
      coeff_segreHypersurface n d2 h2n]
    simp [Int.pow_zero]
  have hs1 : coeff (segreHypersurface n d1) 2 = -(d1 * d1) := by
    rw [coeff_segreHypersurface n d1 h2n]
    simp [Int.pow_one]
  have hs2 : coeff (segreHypersurface n d2) 2 = -(d2 * d2) := by
    rw [coeff_segreHypersurface n d2 h2n]
    simp [Int.pow_one]
  have hsum : coeff (segreHypersurface n (d1 + d2)) 2 = -((d1 + d2) * (d1 + d2)) := by
    rw [coeff_segreHypersurface n (d1 + d2) h2n]
    simp [Int.pow_one]
    ring
  have hdiff : segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) := by
    have ha := coeff_of_lt (segreHypersurface n (d1 + d2)) h2n
    have hb := coeff_of_lt (naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])) h2n
    rw [← ha, ← hb]
    unfold naiveIE
    rw [coeff_chowSub, coeff_chowAdd, hsum, hs1, hs2, hs12]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have h0 : -(d1 * d2) = 0 := by
    rw [← hdiff, heq, Int.sub_self]
  have hmul : d1 * d2 = 0 := by omega
  rcases Int.mul_eq_zero.mp hmul with h | h
  · exact hd1 h
  · exact hd2 h

lemma part5 (n : Nat) (d1 d2 : Int) :
    segreHypersurface n (d1 + d2) = aluffiResidual n d1 (segreHypersurface n d2) := by
  unfold aluffiResidual
  let L1 := chowAdd (chowOne n) (chowSmul d1 (chowH n))
  let L2 := chowAdd (chowOne n) (chowSmul d2 (chowH n))
  let L12 := chowAdd (chowOne n) (chowSmul (d1 + d2) (chowH n))
  let inv1 := chowLinearInv n d1
  let inv2 := chowLinearInv n d2
  let inv12 := chowLinearInv n (d1 + d2)
  let tw := chowTwist n d1 (segreHypersurface n d2)
  have hL1inv1 : chowMul L1 inv1 = chowOne n := linear_mul_linearInv n d1
  have hL2inv2 : chowMul L2 inv2 = chowOne n := linear_mul_linearInv n d2
  have hL12inv12 : chowMul L12 inv12 = chowOne n := linear_mul_linearInv n (d1 + d2)
  have hstep1 : chowMul L1 (chowAdd (segreHypersurface n d1) (chowMul inv1 tw)) =
      chowAdd (chowSmul d1 (chowH n)) tw := by
    rw [chowMul_add_right, segreHypersurface, ← chowMul_assoc, chowMul_comm L1 (chowSmul d1 (chowH n)),
      chowMul_assoc, hL1inv1, chowMul_one, ← chowMul_assoc, hL1inv1, chowOne_mul]
  have htwL2 : chowMul (chowTwist n d1 L2) tw = chowSmul d2 (twistGen n d1) := by
    change chowMul (chowTwist n d1 L2) (chowTwist n d1 (chowMul (chowSmul d2 (chowH n)) inv2)) = _
    rw [← chowTwist_mul, ← chowMul_assoc, chowMul_comm L2 (chowSmul d2 (chowH n)),
      chowMul_assoc, hL2inv2, chowMul_one, chowTwist_eq_subst, chowSubst_smul,
      chowSubst_H (coeff_twistGen_zero n d1)]
  have htwL2_eq : chowTwist n d1 L2 = chowAdd (chowOne n) (chowSmul d2 (twistGen n d1)) := by
    rw [chowTwist_eq_subst, chowSubst_add, chowSubst_one, chowSubst_smul,
      chowSubst_H (coeff_twistGen_zero n d1)]
  have hprodL : chowMul (chowTwist n d1 L2) L1 = L12 := by
    rw [htwL2_eq, chowMul_add_left, chowOne_mul, chowMul_smul_left,
      twistGen_mul_linear]
    apply chow_ext
    intro i _
    rw [coeff_chowAdd, coeff_chowAdd, coeff_chowAdd, coeff_chowSmul, coeff_chowSmul, coeff_chowSmul]
    ring
  have hstep2 := congrArg (chowMul (chowTwist n d1 L2)) hstep1
  conv_lhs at hstep2 => rw [← chowMul_assoc, hprodL]
  conv_rhs at hstep2 => rw [chowMul_add_right, htwL2]
  have hRHS_eq : chowAdd (chowMul (chowTwist n d1 L2) (chowSmul d1 (chowH n)))
      (chowSmul d2 (twistGen n d1)) = chowSmul (d1 + d2) (chowH n) := by
    rw [htwL2_eq, chowMul_add_left, chowOne_mul, chowMul_smul_left]
    have hsm : chowAdd (chowAdd (chowSmul d1 (chowH n))
          (chowSmul d2 (chowMul (twistGen n d1) (chowSmul d1 (chowH n)))))
          (chowSmul d2 (twistGen n d1)) =
        chowAdd (chowSmul d1 (chowH n))
          (chowSmul d2 (chowMul (twistGen n d1) L1)) := by
      rw [chowMul_add_right, chowMul_one]
      apply chow_ext
      intro i _
      simp only [coeff_chowAdd, coeff_chowSmul]
      ring
    rw [hsm, twistGen_mul_linear]
    apply chow_ext
    intro i _
    simp only [coeff_chowAdd, coeff_chowSmul]
    ring
  rw [hRHS_eq] at hstep2
  have hstep3 := congrArg (chowMul inv12) hstep2
  rw [← chowMul_assoc, chowMul_comm inv12 L12, hL12inv12, chowOne_mul,
    chowMul_comm inv12 (chowSmul (d1 + d2) (chowH n))] at hstep3
  exact hstep3.symm

lemma part6 (n : Nat) (ds1 ds2 : List Int) :
    segreCompleteInt n (ds1 ++ ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) ∧
    chowMul (fultonClass (segreCompleteInt n ds1)) (fultonClass (segreCompleteInt n ds2)) =
      chowMul (chowTangent n) (fultonClass (segreCompleteInt n (ds1 ++ ds2))) := by
  have hmul : segreCompleteInt n (ds1 ++ ds2) =
      chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) := by
    induction ds1 with
    | nil =>
      simp only [List.nil_append, segreCompleteInt]
      rw [chowOne_mul]
    | cons d ds ih =>
      simp only [List.cons_append, segreCompleteInt]
      rw [ih, chowMul_assoc]
  refine ⟨hmul, ?_⟩
  rw [hmul]
  unfold fultonClass
  rw [chowMul_assoc]
  congr 1
  rw [← chowMul_assoc (segreCompleteInt n ds1), chowMul_comm (segreCompleteInt n ds1) (chowTangent n),
    chowMul_assoc (chowTangent n)]

lemma segreCompleteInt_replicate_eq (n k : Nat) :
    segreCompleteInt n (List.replicate k 1) = chowPow (segreHypersurface n 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, segreCompleteInt, chowPow]
    rw [ih]

lemma coeff_chowPow_zero_one {n : Nat} {γ : ChowClass n} (h0 : coeff γ 0 = 1) (k : Nat) :
    coeff (chowPow γ k) 0 = 1 := by
  induction k with
  | zero =>
    rw [chowPow, coeff_chowOne, if_pos rfl]
  | succ k ih =>
    rw [chowPow, coeff_chowMul _ _ (Nat.zero_le n)]
    simp [natSum, h0, ih]

lemma neg_one_sq_pow (m : Nat) : ((-1 : Int) ^ m) * ((-1 : Int) ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ]
    calc ((-1 : Int) ^ m * -1) * ((-1 : Int) ^ m * -1)
        = ((-1 : Int) ^ m * (-1 : Int) ^ m) * ((-1 : Int) * -1) := by ring
      _ = 1 * 1 := by rw [ih]; rfl
      _ = 1 := rfl

lemma blPow_smul_E (n : Nat) (c : Int) :
    ∀ (j : Nat), j ≥ 1 →
      (blPow (blSmul c (blE n)) j).hPart = chowZero n ∧
      ∀ (i : Fin n), (blPow (blSmul c (blE n)) j).ePart i = if i.1 + 1 = j then c ^ j else 0 := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [blPow, blPow]
        unfold blMul blSmul blE blOne
        dsimp only
        apply chow_ext
        intro k hk
        rw [coeff_chowMul _ _ hk, coeff_chowZero]
        apply natSum_eq_zero
        intro t _
        rw [coeff_chowSmul, coeff_chowZero, Int.mul_zero, Int.zero_mul]
      · intro i
        rw [blPow, blPow]
        unfold blMul blSmul blE blOne
        dsimp only
        have hzero : finSumInt (m := i.1) (fun t =>
            (c * if t.1 = 0 then (1 : Int) else 0) * 0) = 0 := by
          rw [finSumInt_eq_natSum]
          apply natSum_eq_zero
          intro t _
          split <;> simp
        rw [hzero]
        by_cases hi0 : i.1 = 0
        · simp [hi0, chowOne]
        · simp [hi0, chowOne]
    | succ j =>
      obtain ⟨ihH, ihE⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · unfold blPow blMul
        dsimp only
        rw [ihH]
        apply chow_ext
        intro k hk
        rw [coeff_chowMul _ _ hk, coeff_chowZero]
        apply natSum_eq_zero
        intro t _
        rw [coeff_chowZero, Int.mul_zero]
      · intro i
        rcases i with ⟨iv, hiv⟩
        have hc0 : (blSmul c (blE n)).hPart ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
          simp [blSmul, blE, chowSmul, chowZero]
        unfold blPow blMul
        dsimp only
        rw [hc0, ihH]
        simp only [chowZero, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
        rw [finSumInt_eq_natSum]
        cases iv with
        | zero =>
          simp [natSum]
        | succ m =>
          have h0lt : 0 < m + 1 := Nat.zero_lt_succ m
          have huniq : natSum (m + 1) (fun t =>
              if h : t < m + 1 then
                (blSmul c (blE n)).ePart ⟨t, Nat.lt_trans h hiv⟩ *
                (blPow (blSmul c (blE n)) (j + 1)).ePart ⟨m + 1 - 1 - t, by omega⟩
              else 0) =
              (blSmul c (blE n)).ePart ⟨0, Nat.lt_trans h0lt hiv⟩ *
              (blPow (blSmul c (blE n)) (j + 1)).ePart ⟨m + 1 - 1 - 0, by omega⟩ := by
            apply natSum_unique h0lt
            intro t ht hne
            rw [dif_pos ht]
            simp [blSmul, blE, hne]
          rw [huniq]
          have he0 : (blSmul c (blE n)).ePart ⟨0, Nat.lt_trans h0lt hiv⟩ = c := by
            simp [blSmul, blE]
          rw [he0, ihE]
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          by_cases hmj : m + 1 = j + 1
          · have hmj' : m + 1 + 1 = j + 1 + 1 := by omega
            rw [if_pos hmj, if_pos hmj']
            ring
          · have hmj' : m + 1 + 1 ≠ j + 1 + 1 := by omega
            rw [if_neg hmj, if_neg hmj', Int.mul_zero]

lemma blTwistE_zero (n : Nat) (m : Int) :
    blTwistE n m (blZero n) = blZero n := by
  unfold blTwistE blZero blSmul
  dsimp only
  congr 1
  · funext i
    rw [finSumInt_eq_natSum, finSumInt_eq_natSum]
    rw [natSum_eq_zero (fun k hk => by rw [dif_pos hk]; exact Int.zero_mul _),
      natSum_eq_zero (fun j hj => by rw [dif_pos hj]; exact Int.zero_mul _)]
    rfl
  · funext i
    rw [finSumInt_eq_natSum, finSumInt_eq_natSum]
    rw [natSum_eq_zero (fun k hk => by rw [dif_pos hk]; exact Int.zero_mul _),
      natSum_eq_zero (fun j hj => by rw [dif_pos hj]; exact Int.zero_mul _)]
    rfl

lemma part7 (n : Nat) (hn : 1 ≤ n) :
    blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1) := by
  have hRHS : segreCompleteInt n (List.replicate n 1) =
      (fun k => if k.1 = n then 1 else 0 : ChowClass n) := by
    rw [segreCompleteInt_replicate_eq]
    have hs1 : segreHypersurface n 1 = chowMul (chowH n) (chowLinearInv n 1) := by
      unfold segreHypersurface
      congr 1
      apply chow_ext
      intro i _
      rw [coeff_chowSmul, Int.one_mul]
    rw [hs1, chowPow_mul]
    have hinv0 : coeff (chowPow (chowLinearInv n 1) n) 0 = 1 :=
      coeff_chowPow_zero_one (by rw [coeff_chowLinearInv n 1 (Nat.zero_le n)]; rfl) n
    apply chow_ext
    intro k hk
    rw [coeff_chowMul _ _ hk]
    have hH : ∀ j ≤ n, coeff (chowPow (chowH n) n) j = if j = n then 1 else 0 := by
      intro j hj
      have h1 : chowH n = chowSmul 1 (chowH n) := by
        apply chow_ext
        intro i _
        rw [coeff_chowSmul, Int.one_mul]
      rw [h1, chowPow_smul_H n 1 n j hj]
      by_cases hjn : j = n
      · simp [hjn]
      · simp [hjn]
    rw [coeff_of_lt (fun k => if k.1 = n then 1 else 0 : ChowClass n) hk]
    by_cases hkn : k = n
    · subst k
      have huniq : natSum (n + 1) (fun j => coeff (chowPow (chowH n) n) j * coeff (chowPow (chowLinearInv n 1) n) (n - j)) =
          coeff (chowPow (chowH n) n) n * coeff (chowPow (chowLinearInv n 1) n) (n - n) := by
        apply natSum_unique (Nat.lt_succ_self n)
        intro j hj hne
        rw [hH j (Nat.lt_succ_iff.mp hj), if_neg hne, Int.zero_mul]
      rw [huniq, hH n (Nat.le_refl n), if_pos rfl, Nat.sub_self, hinv0, Int.one_mul]
    · have hz : natSum (k + 1) (fun j => coeff (chowPow (chowH n) n) j * coeff (chowPow (chowLinearInv n 1) n) (k - j)) = 0 := by
        apply natSum_eq_zero
        intro j hj
        have hjn : j ≤ n := by omega
        have hne : j ≠ n := by omega
        rw [hH j hjn, if_neg hne, Int.zero_mul]
      rw [hz, if_neg hkn]
  rw [hRHS]
  cases n with
  | zero => omega
  | succ m =>
    unfold blResidualSegre
    dsimp only
    rw [blTwistE_zero]
    have hrem : blMul (blLinearEInv (m + 1) 1) (blZero (m + 1)) = blZero (m + 1) := by
      unfold blMul blZero
      congr 1
      · apply chow_ext
        intro k hk
        rw [coeff_chowMul _ _ hk, coeff_chowZero]
        apply natSum_eq_zero
        intro j _
        rw [coeff_chowZero, Int.mul_zero]
      · funext j
        simp only [chowZero, Int.mul_zero, Int.add_zero, Int.zero_add]
        rw [finSumInt_eq_natSum]
        apply natSum_eq_zero
        intro i hi
        rw [dif_pos hi]
    rw [hrem]
    have hadd0 : ∀ α : BlChowClass (m + 1), blAdd α (blZero (m + 1)) = α := by
      intro α
      unfold blAdd blZero
      congr 1
      · apply chow_ext
        intro i _
        rw [coeff_chowAdd, coeff_chowZero, Int.add_zero]
      · funext j
        exact Int.add_zero _
    rw [hadd0]
    have hnegR : blSub (blOne (m + 1)) (blAdd (blOne (m + 1)) (blSmul 1 (blE (m + 1)))) =
        blSmul (-1) (blE (m + 1)) := by
      unfold blSub blAdd blOne blSmul blE
      dsimp only
      congr 1
      · apply chow_ext
        intro i _
        rw [coeff_chowSub, coeff_chowAdd, coeff_chowSmul, coeff_chowZero, Int.mul_zero, Int.add_zero,
          Int.sub_self, coeff_chowSmul, coeff_chowZero, Int.mul_zero]
      · funext j
        ring
    have hinvH : (blLinearEInv (m + 1) 1).hPart ⟨0, Nat.zero_lt_succ (m + 1)⟩ = 1 := by
      unfold blLinearEInv blUnitInv
      dsimp only
      rw [hnegR, finSumInt_eq_natSum]
      have huniq : natSum (m + 2) (fun j => if h : j < m + 2 then
          (blPow (blSmul (-1) (blE (m + 1))) j).hPart ⟨0, Nat.zero_lt_succ (m + 1)⟩ else 0) =
          (blPow (blSmul (-1) (blE (m + 1))) 0).hPart ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        apply natSum_unique (Nat.zero_lt_succ (m + 1))
        intro j hj hne
        rw [dif_pos hj, (blPow_smul_E (m + 1) (-1) j (by omega)).1]
        rfl
      rw [huniq]
      rfl
    have hinvE : ∀ i : Fin (m + 1), (blLinearEInv (m + 1) 1).ePart i = (-1 : Int) ^ (i.1 + 1) := by
      intro i
      unfold blLinearEInv blUnitInv
      dsimp only
      rw [hnegR, finSumInt_eq_natSum]
      have hilt : i.1 + 1 < m + 2 := by omega
      have huniq : natSum (m + 2) (fun j => if h : j < m + 2 then
          (blPow (blSmul (-1) (blE (m + 1))) j).ePart i else 0) =
          if h : i.1 + 1 < m + 2 then
            (blPow (blSmul (-1) (blE (m + 1))) (i.1 + 1)).ePart i else 0 := by
        apply natSum_unique hilt
        intro j hj hne
        rw [dif_pos hj]
        cases j with
        | zero => rfl
        | succ j =>
          rw [(blPow_smul_E (m + 1) (-1) (j + 1) (by omega)).2]
          rw [if_neg (by omega)]
      rw [huniq, dif_pos hilt, (blPow_smul_E (m + 1) (-1) (i.1 + 1) (by omega)).2, if_pos rfl]
    let sE := blMul (blSmul 1 (blE (m + 1))) (blLinearEInv (m + 1) 1)
    have hsEH : ∀ k : Fin (m + 2), sE.hPart k = 0 := by
      intro k
      change (chowMul (chowSmul 1 (chowZero (m + 1))) (blLinearEInv (m + 1) 1).hPart) k = 0
      have hk := coeff_of_lt (chowMul (chowSmul 1 (chowZero (m + 1))) (blLinearEInv (m + 1) 1).hPart)
        (Nat.lt_succ_iff.mp k.2)
      rw [← hk, coeff_chowMul _ _ (Nat.lt_succ_iff.mp k.2)]
      apply natSum_eq_zero
      intro j _
      rw [coeff_chowSmul, coeff_chowZero, Int.mul_zero, Int.zero_mul]
    have hsEE : sE.ePart ⟨m, Nat.lt_succ_self m⟩ = (-1 : Int) ^ m := by
      change (blMul (blSmul 1 (blE (m + 1))) (blLinearEInv (m + 1) 1)).ePart ⟨m, Nat.lt_succ_self m⟩ = (-1 : Int) ^ m
      have ha0 : (blSmul 1 (blE (m + 1))).hPart ⟨0, Nat.zero_lt_succ (m + 1)⟩ = 0 := by
        simp [blSmul, blE, chowSmul, chowZero]
      unfold blMul
      dsimp only
      rw [ha0, Int.zero_mul, Int.zero_add, hinvH, Int.mul_one, finSumInt_eq_natSum]
      cases m with
      | zero =>
        simp [blSmul, blE, natSum]
      | succ m' =>
        have hm0 : (blSmul 1 (blE (m' + 2))).ePart ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ = 0 := by
          simp [blSmul, blE]
        rw [hm0, Int.zero_add]
        have h0lt : 0 < m' + 1 := Nat.zero_lt_succ m'
        have huniq : natSum (m' + 1) (fun i => if h : i < m' + 1 then
            (blSmul 1 (blE (m' + 2))).ePart ⟨i, Nat.lt_trans h (Nat.lt_succ_self (m' + 1))⟩ *
            (blLinearEInv (m' + 2) 1).ePart ⟨m' + 1 - 1 - i, by omega⟩ else 0) =
            (blSmul 1 (blE (m' + 2))).ePart ⟨0, Nat.lt_trans h0lt (Nat.lt_succ_self (m' + 1))⟩ *
            (blLinearEInv (m' + 2) 1).ePart ⟨m' + 1 - 1 - 0, by omega⟩ := by
          apply natSum_unique h0lt
          intro i hi hne
          rw [dif_pos hi]
          simp [blSmul, blE, hne]
        rw [huniq]
        have he0 : (blSmul 1 (blE (m' + 2))).ePart ⟨0, Nat.lt_trans h0lt (Nat.lt_succ_self (m' + 1))⟩ = 1 := by
          simp [blSmul, blE]
        rw [he0, Int.one_mul, hinvE ⟨m' + 1 - 1 - 0, by omega⟩]
        simp
    funext k
    unfold blPushforward
    dsimp only
    split
    · next hk =>
      rw [hsEH k, hsEE, Int.zero_add, neg_one_sq_pow m]
    · next hk =>
      rw [hsEH k]

lemma segreCompleteInt_pair_3 (d1 d2 : Int) :
    segreCompleteInt 3 [d1, d2] =
      (fun k => if k.1 = 2 then d1 * d2 else if k.1 = 3 then -(d1 * d2 * (d1 + d2)) else 0 : ChowClass 3) := by
  apply chow_ext
  intro k hk
  rw [coeff_of_lt (fun k => if k.1 = 2 then d1 * d2 else if k.1 = 3 then -(d1 * d2 * (d1 + d2)) else 0 : ChowClass 3) hk]
  simp only [segreCompleteInt, chowMul_one]
  rw [coeff_chowMul _ _ hk]
  rcases k with _ | _ | _ | _ | k
  · simp [natSum, coeff_segreHypersurface]
  · simp [natSum, coeff_segreHypersurface]
  · simp [natSum, coeff_segreHypersurface]
  · simp [natSum, coeff_segreHypersurface]
    ring
  · omega

lemma part2 :
    (let sL := segreCompleteInt 3 [1, 1]
     let sSkew := chowAdd sL sL
     let sInt := segreCompleteInt 3 [1, 2]
     sSkew ≠ sInt ∧
     ¬ ∃ F : ChowClass 3 → ChowClass 3 → ChowClass 3, F sL sL = sSkew ∧ F sL sL = sInt) := by
  dsimp only
  have h11 := segreCompleteInt_pair_3 1 1
  have h12 := segreCompleteInt_pair_3 1 2
  have hne : chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1]) ≠
      segreCompleteInt 3 [1, 2] := by
    intro h
    have h3 := congrFun h ⟨3, by decide⟩
    rw [h11, h12] at h3
    revert h3
    decide
  refine ⟨hne, ?_⟩
  rintro ⟨F, h1, h2⟩
  exact hne (h1.symm.trans h2)

lemma part3a :
    (let sL1 := segreHypersurface 2 1
     let sPt := segreCompleteInt 2 [1, 1]
     let sUnion := segreHypersurface 2 2
     sUnion ≠ naiveIE sL1 sL1 sPt ∧
     sUnion ⟨2, by decide⟩ = -4 ∧
     naiveIE sL1 sL1 sPt ⟨2, by decide⟩ = -3 ∧
     blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = sUnion) := by
  dsimp only
  have h1 : segreHypersurface 2 2 ⟨2, by decide⟩ = -4 := by decide_cbv
  have h2 : naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1) (segreCompleteInt 2 [1, 1])
      ⟨2, by decide⟩ = -3 := by decide_cbv
  have hne : segreHypersurface 2 2 ≠
      naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1) (segreCompleteInt 2 [1, 1]) := by
    intro h
    have := congrFun h ⟨2, by decide⟩
    rw [h1, h2] at this
    omega
  have hbl : blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = segreHypersurface 2 2 := by
    funext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · decide_cbv
    · decide_cbv
    · decide_cbv
    · omega
  exact ⟨hne, h1, h2, hbl⟩

lemma part4_snc :
    blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) =
      (fun k => if k.1 = 2 then 3 else if k.1 = 3 then -10 else 0 : ChowClass 3) := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | i
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · omega

lemma part4 :
    (let sCoplanar := segreCompleteInt 3 [1, 3]
     let sNonCoplanar := blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))
     sCoplanar ≠ sNonCoplanar ∧
     sCoplanar ⟨2, by decide⟩ = 3 ∧ sCoplanar ⟨3, by decide⟩ = -12 ∧
     sNonCoplanar ⟨2, by decide⟩ = 3 ∧ sNonCoplanar ⟨3, by decide⟩ = -10 ∧
     virtualEuler sCoplanar = 0 ∧ virtualEuler sNonCoplanar = 2) := by
  dsimp only
  have hcop := segreCompleteInt_pair_3 1 3
  have hsnc := part4_snc
  have hc2 : segreCompleteInt 3 [1, 3] ⟨2, by decide⟩ = 3 := by rw [hcop]; decide
  have hc3 : segreCompleteInt 3 [1, 3] ⟨3, by decide⟩ = -12 := by rw [hcop]; decide
  have hn2 : blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) ⟨2, by decide⟩ = 3 := by
    rw [hsnc]; decide
  have hn3 : blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) ⟨3, by decide⟩ = -10 := by
    rw [hsnc]; decide
  have hve1 : virtualEuler (segreCompleteInt 3 [1, 3]) = 0 := by rw [hcop]; decide_cbv
  have hve2 : virtualEuler (blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))) = 2 := by
    rw [hsnc]; decide_cbv
  have hne : segreCompleteInt 3 [1, 3] ≠
      blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3)) := by
    intro h
    have := congrFun h ⟨3, by decide⟩
    rw [hc3, hn3] at this
    omega
  exact ⟨hne, hc2, hc3, hn2, hn3, hve1, hve2⟩

lemma part8 :
    (let sL2 := segreHypersurface 2 1
     let sPt2 := segreCompleteInt 2 [1, 1]
     let csm2 := naiveIE (fultonClass sL2) (fultonClass sL2) (fultonClass sPt2)
     let cF2 := fultonClass (segreHypersurface 2 2)
     csm2 ⟨2, by decide⟩ = 3 ∧
     cF2 ⟨2, by decide⟩ = 2 ∧
     chowSub csm2 cF2 = sPt2) := by
  dsimp only
  have h1 : naiveIE (fultonClass (segreHypersurface 2 1)) (fultonClass (segreHypersurface 2 1))
      (fultonClass (segreCompleteInt 2 [1, 1])) ⟨2, by decide⟩ = 3 := by decide_cbv
  have h2 : fultonClass (segreHypersurface 2 2) ⟨2, by decide⟩ = 2 := by decide_cbv
  have h3 : chowSub (naiveIE (fultonClass (segreHypersurface 2 1)) (fultonClass (segreHypersurface 2 1))
      (fultonClass (segreCompleteInt 2 [1, 1]))) (fultonClass (segreHypersurface 2 2)) =
      segreCompleteInt 2 [1, 1] := by
    funext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · decide_cbv
    · decide_cbv
    · decide_cbv
    · omega
  exact ⟨h1, h2, h3⟩

end OMA.P_mo_250782

theorem OMA.solution : type_of% @OMA.S_mo_250782.main := by
  refine ⟨?_, OMA.P_mo_250782.part2, OMA.P_mo_250782.part3a, ?_,
    OMA.P_mo_250782.part4, ?_, ?_, ?_, OMA.P_mo_250782.part8⟩
  · intro n α β γ d d1 d2
    exact ⟨OMA.P_mo_250782.chowMul_comm α β,
      OMA.P_mo_250782.chowMul_assoc α β γ,
      OMA.P_mo_250782.chowOne_mul α,
      OMA.P_mo_250782.linear_mul_linearInv n d,
      OMA.P_mo_250782.chowTwist_zero n α,
      OMA.P_mo_250782.chowTwist_comp n d1 d2 α,
      OMA.P_mo_250782.chowTwist_mul n d α β⟩
  · intro n hn d1 d2 hd1 hd2
    exact OMA.P_mo_250782.part3b n hn d1 d2 hd1 hd2
  · intro n d1 d2
    exact OMA.P_mo_250782.part5 n d1 d2
  · intro n ds1 ds2
    exact OMA.P_mo_250782.part6 n ds1 ds2
  · intro n hn
    exact OMA.P_mo_250782.part7 n hn
