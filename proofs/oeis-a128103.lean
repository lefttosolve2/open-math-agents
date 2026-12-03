import OMAStatements.S_oeis_a128103
import Mathlib

/-!
# Proof of OEIS A128103 Conjecture

We prove that the number `a(n)` of permutations of `Fin n` with an even number of rises equals
`Sum_{k = 0..n} Sum_{j = 0..k} (-1)^(n + j) * C(n, k - j) * j^n`:
1. Establish the Eulerian recurrence for `eul n k = #{σ ∈ S_n | rises σ = k}` via inserting
   the maximum element `Fin.last n` at position `p : Fin (n + 1)`.
2. Prove by induction that `eul n k = eF n k = B n (k + 1) - B n k`, where
   `B n k = ∑_{j=0..k} (-1)^(k - j) * C(n, k - j) * j^n`.
3. Telescope `∑_{k=0..n} (-1)^(n + k) * B n k`:
   - For odd `n`, it equals `∑_{k even} eul n k = a(n)`.
   - For even `n >= 2`, it equals `∑_{k odd} eul n k`, which equals `∑_{k even} eul n k`
     by permutation reversal `σ ↦ Fin.revPerm.trans σ` (`rises (Fin.revPerm.trans σ) = n - 1 - rises σ`).
-/

namespace O12

open Finset OMA.S_oeis_a128103

def eul (n k : ℕ) : ℕ :=
  (univ.filter fun σ : Equiv.Perm (Fin n) => rises σ = k).card

def B (n k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n

def eF (n k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 2),
    (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n

lemma B_zero (n : ℕ) (hn : 1 ≤ n) : B n 0 = 0 := by
  unfold B
  rw [sum_range_one]
  simp [zero_pow (by omega : n ≠ 0)]

lemma efBB (n k : ℕ) :
    eF n k = B n (k + 1) - B n k := by
  unfold eF B
  rw [sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n)]
  rw [sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose n (k + 1 - j) : ℤ) * (j : ℤ) ^ n)]
  simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

lemma ef0 (n : ℕ) (hn : 1 ≤ n) : eF n 0 = 1 := by
  unfold eF
  rw [sum_range_succ, sum_range_one]
  simp [zero_pow (by omega : n ≠ 0)]

lemma ef1 (k : ℕ) : eF 1 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => exact ef0 1 le_rfl
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    unfold eF
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have hrest : ∑ j ∈ range k,
        (-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose 2 (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ 1 = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjlt : j < k := mem_range.mp hj
      have hgt : 2 < k + 1 + 1 - j := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    rw [hrest, zero_add]
    have h1 : k + 1 + 1 - k = 2 := by omega
    have h2 : k + 1 + 1 - (k + 1) = 1 := by omega
    have h3 : k + 1 + 1 - (k + 1 + 1) = 0 := by omega
    rw [h1, h2, h3]
    norm_num
    ring

lemma cmi (n k r : ℕ) (hr : 1 ≤ r) :
    ((k + 2 : ℤ) - (r : ℤ)) * (Nat.choose (n + 2) r : ℤ) =
    (k + 2 : ℤ) * (Nat.choose (n + 1) r : ℤ) -
    ((n : ℤ) - (k : ℤ)) * (Nat.choose (n + 1) (r - 1) : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  have h1 : Nat.choose (n + 2) (m + 1) = Nat.choose (n + 1) (m + 1) + Nat.choose (n + 1) m := by
    rw [Nat.choose_succ_succ, add_comm]
  have h2 : (m + 1) * Nat.choose (n + 1) (m + 1) = (n + 1 - m) * Nat.choose (n + 1) m := by
    by_cases hmn : m + 1 ≤ n + 1
    · have h3 := Nat.choose_succ_right_eq (n + 1) m
      linarith
    · have hlt1 : n + 1 < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, mul_zero]
      by_cases hmn2 : m ≤ n + 1
      · have : n + 1 - m = 0 := by omega
        rw [this, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have h2z : ((m + 1 : ℕ) : ℤ) * (Nat.choose (n + 1) (m + 1) : ℤ) =
      ((n + 1 : ℤ) - (m : ℤ)) * (Nat.choose (n + 1) m : ℤ) := by
    by_cases hmn : m ≤ n + 1
    · have := congrArg (Nat.cast (R := ℤ)) h2
      push_cast [Nat.cast_sub hmn] at this
      exact this
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [h1]
  have hsub' : m + 1 - 1 = m := by omega
  rw [hsub']
  push_cast at h2z ⊢
  linarith

lemma efS (n k : ℕ) :
    eF (n + 1) (k + 1) =
    (k + 2 : ℤ) * eF n (k + 1) + ((n : ℤ) - (k : ℤ)) * eF n k := by
  unfold eF
  rw [mul_sum, mul_sum]
  rw [sum_range_succ (f := fun j => (-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose (n + 1 + 1) (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ (n + 1))]
  rw [sum_range_succ (f := fun j => (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 1 + 1 - j) * (Nat.choose (n + 1) (k + 1 + 1 - j) : ℤ) * (j : ℤ) ^ n))]
  have htop : (-1 : ℤ) ^ (k + 1 + 1 - (k + 2)) * (Nat.choose (n + 1 + 1) (k + 1 + 1 - (k + 2)) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ (n + 1) =
      (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 1 + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 1 + 1 - (k + 2)) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ n) := by
    have hz : k + 1 + 1 - (k + 2) = 0 := by omega
    rw [hz, pow_zero, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, pow_succ]
    push_cast
    ring
  rw [htop]
  conv_rhs => rw [add_right_comm, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjk : j < k + 2 := mem_range.mp hj
  have hr1 : 1 ≤ k + 2 - j := by omega
  have hident := cmi n k (k + 2 - j) hr1
  have hj_eq : (k + 2 : ℤ) - ((k + 2 - j : ℕ) : ℤ) = (j : ℤ) := by
    have : (k + 2 - j : ℕ) + j = k + 2 := by omega
    have hz := congrArg (Nat.cast (R := ℤ)) this
    push_cast at hz
    linarith
  rw [hj_eq] at hident
  have hr_eq1 : k + 1 + 1 - j = k + 2 - j := by omega
  have hr_eq2 : k + 2 - j - 1 = k + 1 - j := by omega
  rw [hr_eq2] at hident
  rw [hr_eq1, pow_succ (j : ℤ) n]
  have hsign : (-1 : ℤ) ^ (k + 2 - j) = -((-1 : ℤ) ^ (k + 1 - j)) := by
    have : k + 2 - j = (k + 1 - j) + 1 := by omega
    rw [this, pow_succ]
    ring
  calc (-1 : ℤ) ^ (k + 2 - j) * (Nat.choose (n + 1 + 1) (k + 2 - j) : ℤ) * ((j : ℤ) ^ n * (j : ℤ))
      = (-1 : ℤ) ^ (k + 2 - j) * ((j : ℤ) * (Nat.choose (n + 2) (k + 2 - j) : ℤ)) * (j : ℤ) ^ n := by ring
    _ = (-1 : ℤ) ^ (k + 2 - j) * ((k + 2 : ℤ) * (Nat.choose (n + 1) (k + 2 - j) : ℤ) -
          ((n : ℤ) - (k : ℤ)) * (Nat.choose (n + 1) (k + 1 - j) : ℤ)) * (j : ℤ) ^ n := by rw [hident]
    _ = (k + 2 : ℤ) * ((-1 : ℤ) ^ (k + 2 - j) * (Nat.choose (n + 1) (k + 2 - j) : ℤ) * (j : ℤ) ^ n) +
        ((n : ℤ) - (k : ℤ)) * ((-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) * (j : ℤ) ^ n) := by
          rw [hsign]; ring

/-! ### Indicator form of `rises` and insertion bijection -/

def iR {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i + 1 < n then if σ ⟨i, by omega⟩ < σ ⟨i + 1, h⟩ then 1 else 0 else 0

lemma resir {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rises σ = ∑ i ∈ range (n - 1), iR σ i := by
  unfold rises
  rw [card_filter, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold iR
  have hi : i.1 + 1 < n := by omega
  simp [hi]

lemma rLt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    rises σ < n := by
  unfold rises
  calc (univ.filter fun i : Fin (n - 1) =>
        σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩).card
      ≤ (univ : Finset (Fin (n - 1))).card := card_filter_le _ _
    _ = n - 1 := by simp
    _ < n := by omega

lemma rlp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rises σ ≤ n - 1 := by
  unfold rises
  calc (univ.filter fun i : Fin (n - 1) =>
        σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩).card
      ≤ (univ : Finset (Fin (n - 1))).card := card_filter_le _ _
    _ = n - 1 := by simp

def ilf {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) :=
  fun i =>
    if h : i = p then Fin.last n
    else if hlt : i.1 < p.1 then
      (σ ⟨i.1, by omega⟩).castSucc
    else
      (σ ⟨i.1 - 1, by omega⟩).castSucc

def ilif {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) :=
  fun y =>
    if h : y = Fin.last n then p
    else p.succAbove (σ.symm ⟨y.1, by have := y.2; have : y.1 ≠ n := fun heq => h (Fin.ext heq); omega⟩)

def iP {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := ilf σ p
  invFun := ilif σ p
  left_inv i := by
    unfold ilf ilif
    by_cases hip : i = p
    · simp [hip]
    · simp only [hip, ↓reduceDIte]
      by_cases hlt : i.1 < p.1
      · simp only [hlt, ↓reduceDIte]
        have hne : (σ ⟨i.1, by omega⟩).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
        simp only [hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta, Equiv.symm_apply_apply]
        ext
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr hlt
      · simp only [hlt, ↓reduceDIte]
        have hne : (σ ⟨i.1 - 1, by omega⟩).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
        simp only [hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta, Equiv.symm_apply_apply]
        have hgt : p.1 < i.1 := by
          have : i.1 ≠ p.1 := fun heq => hip (Fin.ext heq)
          omega
        ext
        rw [Fin.succAbove_of_le_castSucc]
        · simp; omega
        · exact Fin.le_def.mpr (by simp; omega)
  right_inv y := by
    unfold ilf ilif
    by_cases hyl : y = Fin.last n
    · simp [hyl]
    · simp only [hyl, ↓reduceDIte]
      generalize_proofs hy_lt
      set q : Fin n := σ.symm ⟨y.1, hy_lt⟩
      have hne : p.succAbove q ≠ p := Fin.succAbove_ne p q
      rw [dif_neg hne]
      by_cases hqp : q.castSucc < p
      · have hval : (p.succAbove q).1 = q.1 := by
          rw [Fin.succAbove_of_castSucc_lt p q hqp]; rfl
        have hlt : (p.succAbove q).1 < p.1 := by rw [hval]; exact hqp
        rw [dif_pos hlt]
        ext
        simp only [Fin.val_castSucc]
        have heq : (⟨(p.succAbove q).1, by omega⟩ : Fin n) = q := Fin.ext hval
        rw [heq]
        have hsq : σ q = ⟨y.1, hy_lt⟩ := Equiv.apply_symm_apply σ _
        exact congrArg Fin.val hsq
      · have hle : p ≤ q.castSucc := le_of_not_gt hqp
        have hval : (p.succAbove q).1 = q.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc p q hle]; rfl
        have hlt : ¬ (p.succAbove q).1 < p.1 := by
          rw [hval]; have : p.1 ≤ q.1 := hle; omega
        rw [dif_neg hlt]
        ext
        simp only [Fin.val_castSucc]
        have heq : (⟨(p.succAbove q).1 - 1, by omega⟩ : Fin n) = q := Fin.ext (by simp [hval])
        rw [heq]
        have hsq : σ q = ⟨y.1, hy_lt⟩ := Equiv.apply_symm_apply σ _
        exact congrArg Fin.val hsq

lemma ipAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    iP σ p p = Fin.last n := by
  simp [iP, ilf]

lemma ipLt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin (n + 1)) (hlt : i.1 < p.1) :
    iP σ p i = (σ ⟨i.1, by omega⟩).castSucc := by
  have hne : i ≠ p := fun h => by subst h; omega
  simp [iP, ilf, hne, hlt]

lemma ipGt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (i : Fin (n + 1)) (hgt : p.1 < i.1) :
    iP σ p i = (σ ⟨i.1 - 1, by omega⟩).castSucc := by
  have hne : i ≠ p := fun h => by subst h; omega
  have hnlt : ¬ i.1 < p.1 := by omega
  simp [iP, ilf, hne, hnlt]

lemma ipBj (n : ℕ) :
    Function.Bijective (fun x : Equiv.Perm (Fin n) × Fin (n + 1) => iP x.1 x.2) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n) × Fin (n + 1)) =
      Fintype.card (Equiv.Perm (Fin (n + 1))) := by
    simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro ⟨σ₁, p₁⟩ ⟨σ₂, p₂⟩ h
  dsimp only at h
  have hp : p₁ = p₂ := by
    have h1 : iP σ₁ p₁ p₁ = Fin.last n := ipAt σ₁ p₁
    rw [h] at h1
    have h2 : iP σ₂ p₂ p₂ = Fin.last n := ipAt σ₂ p₂
    exact (iP σ₂ p₂).injective (h1.trans h2.symm)
  subst hp
  congr 1
  ext i
  have hval := congrArg (fun τ => τ (p₁.succAbove i)) h
  by_cases hlt : i.castSucc < p₁
  · have hi1 : (p₁.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt p₁ i hlt]; rfl
    have hlt' : (p₁.succAbove i).1 < p₁.1 := by rw [hi1]; exact hlt
    rw [ipLt σ₁ p₁ _ hlt', ipLt σ₂ p₁ _ hlt'] at hval
    have heq := Fin.castSucc_injective _ hval
    have : (⟨(p₁.succAbove i).1, by omega⟩ : Fin n) = i := Fin.ext hi1
    rw [this] at heq
    exact congrArg Fin.val heq
  · have hle : p₁ ≤ i.castSucc := le_of_not_gt hlt
    have hi1 : (p₁.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc p₁ i hle]; rfl
    have hgt' : p₁.1 < (p₁.succAbove i).1 := by rw [hi1]; have : p₁.1 ≤ i.1 := hle; omega
    rw [ipGt σ₁ p₁ _ hgt', ipGt σ₂ p₁ _ hgt'] at hval
    have heq := Fin.castSucc_injective _ hval
    have : (⟨(p₁.succAbove i).1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp [hi1])
    rw [this] at heq
    exact congrArg Fin.val heq

lemma rip0 {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    rises (iP σ 0) = rises σ := by
  rw [resir, resir]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, sum_range_succ']
  have h0 : iR (iP σ 0) 0 = 0 := by
    unfold iR
    have hlt : 0 + 1 < n + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hval0 : iP σ 0 ⟨0, by omega⟩ = Fin.last n := ipAt σ 0
    rw [hval0]
    have hnot : ¬ Fin.last n < iP σ 0 ⟨1, hlt⟩ := not_lt.mpr (Fin.le_last _)
    simp [hnot]
  rw [h0, add_zero]
  apply sum_congr rfl
  intro j hj
  have hjn : j < n - 1 := mem_range.mp hj
  unfold iR
  have h1 : j + 1 + 1 < n + 1 := by omega
  have h2 : j + 1 < n := by omega
  simp only [h1, h2, ↓reduceDIte]
  rw [ipGt σ 0 ⟨j + 1, by omega⟩ (by simp),
      ipGt σ 0 ⟨j + 1 + 1, h1⟩ (by simp)]
  simp only [Nat.add_sub_cancel, Fin.castSucc_lt_castSucc_iff]

lemma ripl {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    rises (iP σ (Fin.last n)) = rises σ + 1 := by
  rw [resir, resir]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hjn : j < n - 1 := mem_range.mp hj
    unfold iR
    have h1 : j + 1 < n + 1 := by omega
    have h2 : j + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [ipLt σ (Fin.last n) ⟨j, by omega⟩ (by simp; omega),
        ipLt σ (Fin.last n) ⟨j + 1, h1⟩ (by simp; omega)]
    simp only [Fin.castSucc_lt_castSucc_iff]
  · unfold iR
    have h1 : n - 1 + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    rw [ipLt σ (Fin.last n) ⟨n - 1, by omega⟩ (by simp; omega)]
    have hlast : (⟨n - 1 + 1, h1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    rw [hlast, ipAt]
    have hlt : (σ ⟨n - 1, by omega⟩).castSucc < Fin.last n := Fin.castSucc_lt_last _
    simp [hlt]

lemma ripm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) (hp0 : 0 < p.1) (hpn : p.1 < n) :
    rises (iP σ p) + iR σ (p.1 - 1) =
    rises σ + 1 := by
  rw [resir, resir]
  set j := p.1 - 1
  have hjlt : j < n - 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  rw [hsub1]
  -- Split range n at j + 2 and range (n - 1) at j + 1
  have hsumL : ∑ i ∈ range n, iR (iP σ p) i =
      (∑ i ∈ range j, iR (iP σ p) i) +
      iR (iP σ p) j +
      iR (iP σ p) (j + 1) +
      (∑ i ∈ range (n - 2 - j), iR (iP σ p) (j + 2 + i)) := by
    have hrange : range n = range ((j + 2) + (n - 2 - j)) := by congr 1; omega
    rw [hrange, sum_range_add, sum_range_succ, sum_range_succ]
  have hsumR : ∑ i ∈ range (n - 1), iR σ i =
      (∑ i ∈ range j, iR σ i) +
      iR σ j +
      (∑ i ∈ range (n - 2 - j), iR σ (j + 1 + i)) := by
    have hrange : range (n - 1) = range ((j + 1) + (n - 2 - j)) := by congr 1; omega
    rw [hrange, sum_range_add, sum_range_succ]
  rw [hsumL, hsumR]
  have hpre : ∑ i ∈ range j, iR (iP σ p) i = ∑ i ∈ range j, iR σ i := by
    apply sum_congr rfl
    intro i hi
    have hij : i < j := mem_range.mp hi
    unfold iR
    have h1 : i + 1 < n + 1 := by omega
    have h2 : i + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [ipLt σ p ⟨i, by omega⟩ (by simp; omega),
        ipLt σ p ⟨i + 1, h1⟩ (by simp; omega)]
    simp only [Fin.castSucc_lt_castSucc_iff]
  have hpost : ∑ i ∈ range (n - 2 - j), iR (iP σ p) (j + 2 + i) =
      ∑ i ∈ range (n - 2 - j), iR σ (j + 1 + i) := by
    apply sum_congr rfl
    intro i hi
    have him : i < n - 2 - j := mem_range.mp hi
    unfold iR
    have h1 : j + 2 + i + 1 < n + 1 := by omega
    have h2 : j + 1 + i + 1 < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [ipGt σ p ⟨j + 2 + i, by omega⟩ (by simp; omega),
        ipGt σ p ⟨j + 2 + i + 1, h1⟩ (by simp; omega)]
    have heq1 : (⟨j + 2 + i - 1, by omega⟩ : Fin n) = ⟨j + 1 + i, by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨j + 2 + i + 1 - 1, by omega⟩ : Fin n) = ⟨j + 1 + i + 1, h2⟩ := Fin.ext (by dsimp; omega)
    rw [heq1, heq2]
    simp only [Fin.castSucc_lt_castSucc_iff]
  have hmid1 : iR (iP σ p) j = 1 := by
    unfold iR
    have h1 : j + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    rw [ipLt σ p ⟨j, by omega⟩ (by simp; omega)]
    have hp_eq : (⟨j + 1, h1⟩ : Fin (n + 1)) = p := Fin.ext (by simp; omega)
    rw [hp_eq, ipAt]
    have hlt : (σ ⟨j, by omega⟩).castSucc < Fin.last n := Fin.castSucc_lt_last _
    simp [hlt]
  have hmid2 : iR (iP σ p) (j + 1) = 0 := by
    unfold iR
    have h1 : j + 1 + 1 < n + 1 := by omega
    simp only [h1, ↓reduceDIte]
    have hp_eq : (⟨j + 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by simp; omega)
    rw [hp_eq, ipAt]
    have hnot : ¬ Fin.last n < iP σ p ⟨j + 1 + 1, h1⟩ := not_lt.mpr (Fin.le_last _)
    simp [hnot]
  rw [hpre, hpost, hmid1, hmid2]
  omega

lemma ripc {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    rises (iP σ p) = rises σ ∨
    rises (iP σ p) = rises σ + 1 := by
  by_cases hp0 : p.1 = 0
  · left; have : p = 0 := Fin.ext hp0; subst this; exact rip0 hn σ
  · by_cases hpn : p.1 = n
    · right; have : p = Fin.last n := Fin.ext hpn; subst this; exact ripl hn σ
    · have hm := ripm hn σ p (by omega) (by omega)
      have h01 : iR σ (p.1 - 1) = 0 ∨ iR σ (p.1 - 1) = 1 := by
        unfold iR; split_ifs <;> simp
      rcases h01 with h | h <;> omega

lemma cpsr {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun p : Fin (n + 1) =>
      rises (iP σ p) = rises σ).card =
    rises σ + 1 := by
  let g : ℕ → ℕ := fun p =>
    if h : p < n + 1 then
      if rises (iP σ ⟨p, h⟩) = rises σ then 1 else 0
    else 0
  have hcard : (univ.filter fun p : Fin (n + 1) =>
      rises (iP σ p) = rises σ).card =
      ∑ p ∈ range (n + 1), g p := by
    rw [card_filter, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro p _
    dsimp only [g]
    rw [dif_pos p.2]
  rw [hcard, sum_range_succ']
  have hg0 : g 0 = 1 := by
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    simp [g, h0, rip0 hn σ]
  rw [hg0]
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, sum_range_succ]
  have hgn : g (n - 1 + 1) = 0 := by
    have hlast : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    have hlt : n - 1 + 1 < n + 1 := by omega
    simp only [g, hlt, ↓reduceDIte, hlast, ripl hn σ]
    simp
  rw [hgn, add_zero, resir]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjn : j < n - 1 := mem_range.mp hj
  have hlt : j + 1 < n + 1 := by omega
  simp only [g, hlt, ↓reduceDIte]
  have hm := ripm hn σ ⟨j + 1, hlt⟩ (by simp) (by simp; omega)
  simp only [Nat.add_sub_cancel] at hm
  have h01 : iR σ j = 0 ∨ iR σ j = 1 := by unfold iR; split_ifs <;> simp
  rcases h01 with h | h
  · rw [h] at hm ⊢
    have hne : rises (iP σ ⟨j + 1, hlt⟩) ≠ rises σ := by omega
    simp [hne]
  · rw [h] at hm ⊢
    have heq : rises (iP σ ⟨j + 1, hlt⟩) = rises σ := by omega
    simp [heq]

lemma cpir {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun p : Fin (n + 1) =>
      rises (iP σ p) = rises σ + 1).card =
    n - rises σ := by
  have hcompl : (univ.filter fun p : Fin (n + 1) =>
      rises (iP σ p) = rises σ + 1) =
      (univ.filter fun p : Fin (n + 1) =>
      ¬ (rises (iP σ p) = rises σ)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rcases ripc hn σ p with h | h <;> omega
  rw [hcompl]
  have htot : (univ.filter fun p : Fin (n + 1) =>
      rises (iP σ p) = rises σ).card +
      (univ.filter fun p : Fin (n + 1) =>
      ¬ (rises (iP σ p) = rises σ)).card =
      (univ : Finset (Fin (n + 1))).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp [em]
    · rw [disjoint_filter]; intro p _ h1 h2; exact h2 h1
  rw [cpsr hn σ, card_univ, Fintype.card_fin] at htot
  omega

lemma eu1 (k : ℕ) : eul 1 k = if k = 0 then 1 else 0 := by
  unfold eul
  have hr : ∀ σ : Equiv.Perm (Fin 1), rises σ = 0 := by
    intro σ
    have := rLt le_rfl σ
    omega
  split_ifs with hk
  · subst hk
    simp [hr]
  · apply card_eq_zero.mpr
    ext σ
    simp [hr, Ne.symm hk]

lemma es0 {n : ℕ} (hn : 1 ≤ n) :
    eul (n + 1) 0 = eul n 0 := by
  unfold eul
  let e := Equiv.ofBijective _ (ipBj n)
  have h1 : (univ.filter fun τ : Equiv.Perm (Fin (n + 1)) => rises τ = 0).card =
      (univ.filter fun x : Equiv.Perm (Fin n) × Fin (n + 1) =>
        rises (iP x.1 x.2) = 0).card := by
    apply card_bij (fun τ _ => e.symm τ)
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      have heq : iP (e.symm τ).1 (e.symm τ).2 = τ := e.apply_symm_apply τ
      rw [heq]; exact hτ
    · intro a _ b _ h; exact e.symm.injective h
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨e x, by simp [e, hx], e.symm_apply_apply x⟩
  rw [h1, card_filter, Fintype.sum_prod_type]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ p : Fin (n + 1), if rises (iP σ p) = 0 then 1 else 0) =
      if rises σ = 0 then 1 else 0 := by
    intro σ
    rw [← card_filter]
    by_cases h0 : rises σ = 0
    · rw [if_pos h0]
      have := cpsr hn σ
      rw [h0] at this
      exact this
    · rw [if_neg h0]
      apply card_eq_zero.mpr
      ext p
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rcases ripc hn σ p with h | h <;> omega
  simp_rw [hinner, ← card_filter]

lemma ess {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    eul (n + 1) (k + 1) = (k + 2) * eul n (k + 1) + (n - k) * eul n k := by
  unfold eul
  let e := Equiv.ofBijective _ (ipBj n)
  have h1 : (univ.filter fun τ : Equiv.Perm (Fin (n + 1)) => rises τ = k + 1).card =
      (univ.filter fun x : Equiv.Perm (Fin n) × Fin (n + 1) =>
        rises (iP x.1 x.2) = k + 1).card := by
    apply card_bij (fun τ _ => e.symm τ)
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      have heq : iP (e.symm τ).1 (e.symm τ).2 = τ := e.apply_symm_apply τ
      rw [heq]; exact hτ
    · intro a _ b _ h; exact e.symm.injective h
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨e x, by simp [e, hx], e.symm_apply_apply x⟩
  rw [h1, card_filter, Fintype.sum_prod_type]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ p : Fin (n + 1), if rises (iP σ p) = k + 1 then 1 else 0) =
      (if rises σ = k + 1 then k + 2 else 0) +
      (if rises σ = k then n - k else 0) := by
    intro σ
    rw [← card_filter]
    by_cases h1 : rises σ = k + 1
    · have h2 : rises σ ≠ k := by omega
      rw [if_pos h1, if_neg h2, add_zero]
      have := cpsr hn σ
      rw [h1] at this
      exact this
    · by_cases h2 : rises σ = k
      · rw [if_neg h1, if_pos h2, zero_add]
        have := cpir hn σ
        rw [h2] at this
        exact this
      · rw [if_neg h1, if_neg h2, add_zero]
        apply card_eq_zero.mpr
        ext p
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rcases ripc hn σ p with h | h <;> omega
  simp_rw [hinner]
  rw [sum_add_distrib]
  congr 1
  · rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  · rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

lemma eezge {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k) :
    eul n k = 0 := by
  unfold eul
  apply card_eq_zero.mpr
  ext σ
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  have := rLt hn σ
  omega

lemma eeef (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, (eul n k : ℤ) = eF n k := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro k
      rw [eu1, ef1]
      split_ifs <;> simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ihm := ih hm
      intro k
      cases k with
      | zero =>
        rw [es0 hm, ihm 0, ef0 (m + 1) hm, ef0 (m + 2) (by omega)]
      | succ k =>
        rw [ess hm k, efS (m + 1) k]
        push_cast
        rw [ihm (k + 1), ihm k]
        by_cases hkm : k ≤ m + 1
        · rw [Nat.cast_sub hkm]
          push_cast
          ring
        · have hz : eul (m + 1) k = 0 := eezge hm (by omega)
          have hfz : eF (m + 1) k = 0 := by
            rw [← ihm k, hz, Nat.cast_zero]
          rw [hfz, mul_zero, mul_zero]

lemma rrp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rises (Fin.revPerm.trans σ) + rises σ = n - 1 := by
  rw [resir, resir]
  rw [← sum_range_reflect (fun i => iR (Fin.revPerm.trans σ) i) (n - 1)]
  rw [← sum_add_distrib]
  have h1 : ∀ i ∈ range (n - 1),
      iR (Fin.revPerm.trans σ) (n - 1 - 1 - i) + iR σ i = 1 := by
    intro i hi
    have hin : i < n - 1 := mem_range.mp hi
    unfold iR
    have hlt1 : n - 1 - 1 - i + 1 < n := by omega
    have hlt2 : i + 1 < n := by omega
    simp only [hlt1, hlt2, ↓reduceDIte]
    have heq1 : (Fin.revPerm.trans σ) ⟨n - 1 - 1 - i, by omega⟩ = σ ⟨i + 1, hlt2⟩ := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      congr 1; ext; simp [Fin.val_rev]; omega
    have heq2 : (Fin.revPerm.trans σ) ⟨n - 1 - 1 - i + 1, hlt1⟩ = σ ⟨i, by omega⟩ := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      congr 1; ext; simp [Fin.val_rev]; omega
    rw [heq1, heq2]
    have hne : σ ⟨i, by omega⟩ ≠ σ ⟨i + 1, hlt2⟩ := fun h => by
      have := σ.injective h
      have := congrArg Fin.val this
      simp at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ σ ⟨i + 1, hlt2⟩ < σ ⟨i, by omega⟩ := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · have hnot : ¬ σ ⟨i, by omega⟩ < σ ⟨i + 1, hlt2⟩ := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  rw [sum_congr rfl h1, sum_const, card_range, smul_eq_mul, mul_one]

lemma aese {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ k ∈ range n, if Even k then eul n k else 0 := by
  unfold a eul
  have hpart : (univ.filter fun σ : Equiv.Perm (Fin n) => Even (rises σ)) =
      (range n).biUnion fun k =>
        if Even k then univ.filter fun σ : Equiv.Perm (Fin n) => rises σ = k
        else ∅ := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    constructor
    · intro hev
      refine ⟨rises σ, rLt hn σ, ?_⟩
      simp [hev]
    · rintro ⟨k, _, hk⟩
      split_ifs at hk with hev
      · simp only [mem_filter, mem_univ, true_and] at hk
        rw [hk]; exact hev
      · simp at hk
  rw [hpart, card_biUnion]
  · apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    dsimp only at hσi hσj
    split_ifs at hσi hσj
    · simp only [mem_filter, mem_univ, true_and] at hσi hσj
      exact hij (hσi.symm.trans hσj)
    all_goals simp at hσi hσj

lemma aesoe {n : ℕ} (hn : 1 ≤ n) (hev : Even n) :
    a n = ∑ k ∈ range n, if Odd k then eul n k else 0 := by
  have hodd_card : a n =
      (univ.filter fun σ : Equiv.Perm (Fin n) => Odd (rises σ)).card := by
    unfold a
    apply card_bij (fun σ _ => Fin.revPerm.trans σ)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have hsum := rrp σ
      rcases hev with ⟨m, hm⟩
      rcases hσ with ⟨r, hr⟩
      exact ⟨m - 1 - r, by omega⟩
    · intro a _ b _ h
      ext1 x
      have := congrArg (fun τ => τ (Fin.rev x)) h
      simpa using this
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      refine ⟨Fin.revPerm.trans τ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hsum := rrp τ
        rcases hev with ⟨m, hm⟩
        rcases hτ with ⟨r, hr⟩
        exact ⟨m - 1 - r, by omega⟩
      · ext1 x; simp
  rw [hodd_card]
  have hpart : (univ.filter fun σ : Equiv.Perm (Fin n) => Odd (rises σ)) =
      (range n).biUnion fun k =>
        if Odd k then univ.filter fun σ : Equiv.Perm (Fin n) => rises σ = k
        else ∅ := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    constructor
    · intro hodd
      refine ⟨rises σ, rLt hn σ, ?_⟩
      simp [hodd]
    · rintro ⟨k, _, hk⟩
      split_ifs at hk with hodd
      · simp only [mem_filter, mem_univ, true_and] at hk
        rw [hk]; exact hodd
      · simp at hk
  rw [hpart, card_biUnion]
  · apply sum_congr rfl
    intro k _
    split_ifs <;> simp [eul]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    dsimp only at hσi hσj
    split_ifs at hσi hσj
    · simp only [mem_filter, mem_univ, true_and] at hσi hσj
      exact hij (hσi.symm.trans hσj)
    all_goals simp at hσi hσj

lemma reab (n : ℕ) :
    (∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
      (-1 : ℤ) ^ (n + j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n) =
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n + k) * B n k := by
  apply sum_congr rfl
  intro k _
  unfold B
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsign : (-1 : ℤ) ^ (n + k) * (-1 : ℤ) ^ (k - j) = (-1 : ℤ) ^ (n + j) := by
    rw [← pow_add]
    have heq : n + k + (k - j) = (n + j) + 2 * (k - j) := by omega
    rw [heq, pow_add, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ (n + j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n
      = ((-1 : ℤ) ^ (n + k) * (-1 : ℤ) ^ (k - j)) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n := by
        rw [hsign]
    _ = (-1 : ℤ) ^ (n + k) * ((-1 : ℤ) ^ (k - j) * (Nat.choose n (k - j) : ℤ) * (j : ℤ) ^ n) := by ring

lemma aso (f : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ range (2 * m + 2), (-1 : ℤ) ^ (k + 1) * f k) =
    ∑ j ∈ range (m + 1), (f (2 * j + 1) - f (2 * j)) := by
  induction m with
  | zero =>
    rw [sum_range_succ, sum_range_one, sum_range_one]
    ring
  | succ m ih =>
    have h1 : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
    rw [h1, sum_range_succ, sum_range_succ, ih]
    conv_rhs => rw [sum_range_succ]
    have hp1 : (-1 : ℤ) ^ (2 * m + 2 + 1) = -1 := by
      rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (2 * m + 2 + 1 + 1) = 1 := by
      have : 2 * m + 2 + 1 + 1 = 2 * (m + 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hp1, hp2]
    have ha : 2 * m + 2 = 2 * (m + 1) := by omega
    have hb : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    rw [ha, hb]
    ring

lemma ase (f : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k * f k) =
    f 0 + ∑ j ∈ range m, (f (2 * j + 2) - f (2 * j + 1)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, sum_range_succ, sum_range_succ, ih]
    conv_rhs => rw [sum_range_succ]
    have hp1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [hp1, hp2]
    have ha : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [ha]
    ring

lemma sero (g : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ range (2 * m + 1), if Even k then g k else 0) =
    ∑ j ∈ range (m + 1), g (2 * j) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, sum_range_succ, sum_range_succ, ih]
    conv_rhs => rw [sum_range_succ]
    have hodd : ¬ Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    rw [if_neg hodd, if_pos hev, add_zero]
    have ha : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [ha]

lemma sore (g : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ range (2 * m), if Odd k then g k else 0) =
    ∑ j ∈ range m, g (2 * j + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, sum_range_succ, sum_range_succ, ih]
    conv_rhs => rw [sum_range_succ]
    have hev : ¬ Odd (2 * m) := by intro ⟨r, hr⟩; omega
    have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
    rw [if_neg hev, if_pos hodd, add_zero]

end O12

open Finset OMA.S_oeis_a128103 in
theorem OMA.solution : type_of% @OMA.S_oeis_a128103.main := by
  intro n
  rw [O12.reab]
  cases n with
  | zero =>
    simp only [a, rises, O12.B]
    decide
  | succ n =>
    have hn : 1 ≤ n + 1 := by omega
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- n + 1 = 2 * m (even)
      have h2m : n + 1 = 2 * m := by omega
      rw [O12.aesoe hn ⟨m, hm⟩]
      push_cast
      rw [h2m, O12.sore]
      have hsign : ∀ k ∈ range (2 * m + 1),
          (-1 : ℤ) ^ (2 * m + k) * O12.B (2 * m) k =
          (-1 : ℤ) ^ k * O12.B (2 * m) k := by
        intro k _
        rw [pow_add, pow_mul]
        norm_num
      rw [sum_congr rfl hsign, O12.ase,
          O12.B_zero (2 * m) (by omega), zero_add]
      apply sum_congr rfl
      intro j _
      rw [O12.eeef (2 * m) (by omega) (2 * j + 1),
          O12.efBB]
    · -- n + 1 = 2 * m + 1 (odd)
      rw [O12.aese hn]
      push_cast
      rw [hm, O12.sero]
      have hsign : ∀ k ∈ range (2 * m + 1 + 1),
          (-1 : ℤ) ^ (2 * m + 1 + k) * O12.B (2 * m + 1) k =
          (-1 : ℤ) ^ (k + 1) * O12.B (2 * m + 1) k := by
        intro k _
        rw [show 2 * m + 1 + k = 2 * m + (k + 1) by omega, pow_add, pow_mul]
        norm_num
      rw [sum_congr rfl hsign, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          O12.aso]
      apply sum_congr rfl
      intro j _
      rw [O12.eeef (2 * m + 1) (by omega) (2 * j),
          O12.efBB]
