import OMAStatements.S_oeis_a308843
import Mathlib

namespace OMA.A308843Disproof

open OMA.S_oeis_a308843

private def sqfBit (x : ℕ) : Bool :=
  x != 0 && x % 4 != 0 && x % 9 != 0 && x % 25 != 0 &&
    x % 49 != 0 && x % 121 != 0 && x % 169 != 0

private lemma sqf_iff_bit (x : ℕ) (hx : x ≤ 196) : Squarefree x ↔ sqfBit x = true := by
  constructor
  · intro h
    have h0 : x ≠ 0 := h.ne_zero
    have hnd : ∀ p : ℕ, 2 ≤ p → ¬ p ^ 2 ∣ x := by
      intro p hp hdvd
      have hpu : IsUnit p := h p (by simpa [sq] using hdvd)
      rw [Nat.isUnit_iff] at hpu
      omega
    have h2 : x % 4 ≠ 0 := fun h4 => hnd 2 (by omega) (Nat.dvd_of_mod_eq_zero h4)
    have h3 : x % 9 ≠ 0 := fun h9 => hnd 3 (by omega) (Nat.dvd_of_mod_eq_zero h9)
    have h5 : x % 25 ≠ 0 := fun h25 => hnd 5 (by omega) (Nat.dvd_of_mod_eq_zero h25)
    have h7 : x % 49 ≠ 0 := fun h49 => hnd 7 (by omega) (Nat.dvd_of_mod_eq_zero h49)
    have h11 : x % 121 ≠ 0 := fun h121 => hnd 11 (by omega) (Nat.dvd_of_mod_eq_zero h121)
    have h13 : x % 169 ≠ 0 := fun h169 => hnd 13 (by omega) (Nat.dvd_of_mod_eq_zero h169)
    simp [sqfBit, h0, h2, h3, h5, h7, h11, h13]
  · intro h
    simp only [sqfBit, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0, h4⟩, h9⟩, h25⟩, h49⟩, h121⟩, h169⟩
    intro d hd
    by_contra hdu
    rw [Nat.isUnit_iff] at hdu
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
      exact h0 hd
    have hd2 : 2 ≤ d := by omega
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hp2 : p * p ∣ x := dvd_trans (mul_dvd_mul hpd hpd) hd
    have hple : p * p ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hp2
    have hp14 : p ≤ 14 := by nlinarith
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have hp2ge := hp.two_le
      have h4p : p ≠ 4 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h6p : p ≠ 6 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h8p : p ≠ 8 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h9p : p ≠ 9 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h10p : p ≠ 10 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h12p : p ≠ 12 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      have h14p : p ≠ 14 := fun e => by rw [e] at hp; exact absurd hp (by decide)
      omega
    rcases hcases with heq | heq | heq | heq | heq | heq
    · rw [heq] at hp2; exact h4 (Nat.mod_eq_zero_of_dvd hp2)
    · rw [heq] at hp2; exact h9 (Nat.mod_eq_zero_of_dvd hp2)
    · rw [heq] at hp2; exact h25 (Nat.mod_eq_zero_of_dvd hp2)
    · rw [heq] at hp2; exact h49 (Nat.mod_eq_zero_of_dvd hp2)
    · rw [heq] at hp2; exact h121 (Nat.mod_eq_zero_of_dvd hp2)
    · rw [heq] at hp2; exact h169 (Nat.mod_eq_zero_of_dvd hp2)

private def sumTree (f : ℕ → ℕ) (hi : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if lo ≤ hi then f lo else 0
  | k + 1, lo =>
    if hi < lo then 0
    else sumTree f hi k lo + sumTree f hi k (lo + 2 ^ k)

private lemma sumTree_eq (f : ℕ → ℕ) (hi : ℕ) :
    ∀ k lo, sumTree f hi k lo = ∑ x ∈ Finset.Ico lo (lo + 2 ^ k), if x ≤ hi then f x else 0
  | 0, lo => by simp [sumTree]
  | k + 1, lo => by
    rw [sumTree]
    by_cases h : hi < lo
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      have : ¬ x ≤ hi := by omega
      simp [this]
    · simp only [h, ↓reduceIte]
      rw [sumTree_eq f hi k lo, sumTree_eq f hi k (lo + 2 ^ k)]
      have heq : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by ring
      rw [heq]
      have hle1 : lo ≤ lo + 2 ^ k := Nat.le_add_right lo (2 ^ k)
      have hle2 : lo + 2 ^ k ≤ lo + 2 ^ (k + 1) := by
        rw [← heq]
        exact Nat.le_add_right (lo + 2 ^ k) (2 ^ k)
      exact Finset.sum_Ico_consecutive (fun x => if x ≤ hi then f x else 0) hle1 hle2

private lemma sum_Icc_eq_tree (lo hi k : ℕ) (f : ℕ → ℕ) (hk : hi < lo + 2 ^ k) :
    ∑ x ∈ Finset.Icc lo hi, f x = sumTree f hi k lo := by
  rw [sumTree_eq]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc lo hi) (s₂ := Finset.Ico lo (lo + 2 ^ k))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_Icc] at hx
    simp [hx.2]
  · intro x hx
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx hnot
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hx hnot
    have : ¬ x ≤ hi := by omega
    simp [this]

private def leftCnt (j s : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc (max 1 (s - j)) (s / 2),
    if sqfBit l && sqfBit (s - l) then 1 else 0

private def rightCnt (j rem : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc j (rem / 2),
    if sqfBit i && sqfBit (rem - i) then 1 else 0

private def leftCntFast (j s : ℕ) : ℕ :=
  sumTree (fun l => if sqfBit l && sqfBit (s - l) then 1 else 0) (s / 2) 7 (max 1 (s - j))

private def rightCntFast (j rem : ℕ) : ℕ :=
  sumTree (fun i => if sqfBit i && sqfBit (rem - i) then 1 else 0) (rem / 2) 7 j

private lemma leftCnt_eq_fast (j s : ℕ) (hs : s ≤ 250) : leftCnt j s = leftCntFast j s :=
  sum_Icc_eq_tree (max 1 (s - j)) (s / 2) 7 _ (by omega)

private lemma rightCnt_eq_fast (j rem : ℕ) (hrem : rem ≤ 250) : rightCnt j rem = rightCntFast j rem :=
  sum_Icc_eq_tree j (rem / 2) 7 _ (by omega)

private def aFactored (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (n / 3),
    if sqfBit j then
      j * ∑ s ∈ Finset.Icc 2 (min (2 * j) (n - 3 * j)),
        leftCnt j s * rightCnt j (n - j - s)
    else 0

private def jTermFast (n j : ℕ) : ℕ :=
  if sqfBit j then
    j * sumTree (fun s =>
      let lc := leftCntFast j s
      if lc == 0 then 0 else lc * rightCntFast j (n - j - s))
      (min (2 * j) (n - 3 * j)) 8 2
  else 0

private def aFast (n : ℕ) : ℕ :=
  sumTree (jTermFast n) (n / 3) 7 1

private lemma aFactored_eq_aFast (n : ℕ) (hn : n ≤ 196) : aFactored n = aFast n := by
  rw [aFactored, aFast, sum_Icc_eq_tree 1 (n / 3) 7 _ (by omega)]
  have h1 : ∀ j, j ≤ n / 3 →
      (if sqfBit j then
        j * ∑ s ∈ Finset.Icc 2 (min (2 * j) (n - 3 * j)),
          leftCnt j s * rightCnt j (n - j - s)
      else 0) = jTermFast n j := by
    intro j hj
    unfold jTermFast
    by_cases hsq : sqfBit j = true
    · simp only [hsq, ↓reduceIte]
      congr 1
      rw [sum_Icc_eq_tree 2 (min (2 * j) (n - 3 * j)) 8 _ (by omega)]
      rw [sumTree_eq, sumTree_eq]
      refine Finset.sum_congr rfl fun s hs => ?_
      by_cases hle : s ≤ min (2 * j) (n - 3 * j)
      · simp only [hle, ↓reduceIte]
        have hs250 : s ≤ 250 := by omega
        have hrem250 : n - j - s ≤ 250 := by omega
        rw [leftCnt_eq_fast j s hs250, rightCnt_eq_fast j (n - j - s) hrem250]
        by_cases hlc : leftCntFast j s = 0
        · simp [hlc]
        · simp [hlc]
      · simp [hle]
    · simp [hsq]
  rw [sumTree_eq, sumTree_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ n / 3
  · simp only [hj, ↓reduceIte, h1 j hj]
  · simp [hj]

private lemma a_eq_aFactored (n : ℕ) (hn : n ≤ 196) : a n = aFactored n := by
  unfold a aFactored
  have hstep1 :
      ∑ l ∈ Finset.Icc 1 (n / 5),
        ∑ k ∈ Finset.Icc l ((n - l) / 4),
          ∑ j ∈ Finset.Icc k ((n - k - l) / 3),
            ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2),
              (if Squarefree l ∧ Squarefree k ∧ Squarefree j ∧ Squarefree i ∧
                  Squarefree (n - i - j - k - l) then j else 0) =
      ∑ l ∈ Finset.Icc 1 (n / 5),
        ∑ k ∈ Finset.Icc l ((n - l) / 4),
          ∑ j ∈ Finset.Icc k ((n - k - l) / 3),
            if sqfBit l && sqfBit k && sqfBit j then
              j * rightCnt j (n - j - (l + k))
            else 0 := by
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk =>
      Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hl hk hj
    have hl_le : l ≤ 196 := by omega
    have hk_le : k ≤ 196 := by omega
    have hj_le : j ≤ 196 := by omega
    have hrem : n - j - k - l = n - j - (l + k) := by omega
    have hi_eq :
        ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2),
          (if Squarefree l ∧ Squarefree k ∧ Squarefree j ∧ Squarefree i ∧
              Squarefree (n - i - j - k - l) then j else 0) =
        ∑ i ∈ Finset.Icc j ((n - j - (l + k)) / 2),
          (if sqfBit l && sqfBit k && sqfBit j then
            j * (if sqfBit i && sqfBit (n - j - (l + k) - i) then 1 else 0)
          else 0) := by
      rw [hrem]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Icc] at hi
      have hi_le : i ≤ 196 := by omega
      have hm_eq : n - i - j - k - l = n - j - (l + k) - i := by omega
      have hm_le : n - j - (l + k) - i ≤ 196 := by omega
      simp only [hm_eq, sqf_iff_bit l hl_le, sqf_iff_bit k hk_le, sqf_iff_bit j hj_le,
          sqf_iff_bit i hi_le, sqf_iff_bit (n - j - (l + k) - i) hm_le]
      cases sqfBit l <;> cases sqfBit k <;> cases sqfBit j <;>
        cases sqfBit i <;> cases sqfBit (n - j - (l + k) - i) <;> simp
    rw [hi_eq]
    by_cases hlkj : (sqfBit l && sqfBit k && sqfBit j) = true
    · simp only [hlkj, ↓reduceIte, rightCnt, Finset.mul_sum]
    · simp [hlkj]
  rw [hstep1]
  let f3 (l k j : ℕ) : ℕ :=
    if 1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n then
      if sqfBit l && sqfBit k && sqfBit j then
        j * rightCnt j (n - j - (l + k))
      else 0
    else 0
  have hstep2 :
      ∑ l ∈ Finset.Icc 1 (n / 5),
        ∑ k ∈ Finset.Icc l ((n - l) / 4),
          ∑ j ∈ Finset.Icc k ((n - k - l) / 3),
            (if sqfBit l && sqfBit k && sqfBit j then
              j * rightCnt j (n - j - (l + k))
            else 0) =
      ∑ l ∈ Finset.Icc 1 (n / 3),
        ∑ k ∈ Finset.Icc 1 (n / 3),
          ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j := by
    have hinner1 : ∀ l ∈ Finset.Icc 1 (n / 5), ∀ k ∈ Finset.Icc l ((n - l) / 4),
        ∑ j ∈ Finset.Icc k ((n - k - l) / 3),
          (if sqfBit l && sqfBit k && sqfBit j then
            j * rightCnt j (n - j - (l + k))
          else 0) =
        ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j := by
      intro l hl k hk
      simp only [Finset.mem_Icc] at hl hk
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc k ((n - k - l) / 3)) (s₂ := Finset.Icc 1 (n / 3))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have hc : 1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n := by omega
        simp [f3, hc]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj hnot
        simp only [Finset.mem_Icc] at hj hnot
        have hc : ¬ (1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n) := by omega
        simp [f3, hc]
    have hinner2 : ∀ l ∈ Finset.Icc 1 (n / 5),
        ∑ k ∈ Finset.Icc l ((n - l) / 4), ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j =
        ∑ k ∈ Finset.Icc 1 (n / 3), ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j := by
      intro l hl
      simp only [Finset.mem_Icc] at hl
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc l ((n - l) / 4)) (s₂ := Finset.Icc 1 (n / 3))]
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk hnot
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have hc : ¬ (1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n) := by omega
        simp [f3, hc]
    calc
      _ = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
            ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j :=
        Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => hinner1 l hl k hk
      _ = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc 1 (n / 3),
            ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j :=
        Finset.sum_congr rfl fun l hl => hinner2 l hl
      _ = ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3),
            ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j := by
        symm
        rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (n / 5)) (s₂ := Finset.Icc 1 (n / 3))]
        · intro l hl
          simp only [Finset.mem_Icc] at hl ⊢
          omega
        · intro l hl hnot
          simp only [Finset.mem_Icc] at hl hnot
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_Icc] at hk hj
          have hc : ¬ (1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n) := by omega
          simp [f3, hc]
  rw [hstep2]
  have hcomm :
      ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3), ∑ j ∈ Finset.Icc 1 (n / 3), f3 l k j =
      ∑ j ∈ Finset.Icc 1 (n / 3), ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3), f3 l k j := by
    calc
      _ = ∑ l ∈ Finset.Icc 1 (n / 3), ∑ j ∈ Finset.Icc 1 (n / 3),
            ∑ k ∈ Finset.Icc 1 (n / 3), f3 l k j :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (n / 3), ∑ l ∈ Finset.Icc 1 (n / 3),
            ∑ k ∈ Finset.Icc 1 (n / 3), f3 l k j := Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  by_cases hsj : sqfBit j = true
  · simp only [hsj, ↓reduceIte]
    let g (l k : ℕ) : ℕ :=
      if 1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ l + k ≤ n - 3 * j ∧ 3 * j ≤ n then
        if sqfBit l && sqfBit k then rightCnt j (n - j - (l + k)) else 0
      else 0
    have hf3_eq :
        ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3), f3 l k j =
        j * ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3), g l k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f3, g, hsj, Bool.and_true]
      by_cases hc : 1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ 3 * j + k + l ≤ n
      · have hc' : 1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ l + k ≤ n - 3 * j ∧ 3 * j ≤ n := by omega
        simp only [hc, hc']
        cases sqfBit l <;> cases sqfBit k <;> simp
      · have hc' : ¬ (1 ≤ l ∧ l ≤ k ∧ k ≤ j ∧ l + k ≤ n - 3 * j ∧ 3 * j ≤ n) := by omega
        simp [hc, hc']
    rw [hf3_eq]
    congr 1
    have hprod_left :
        ∑ s ∈ Finset.Icc 2 (min (2 * j) (n - 3 * j)),
          leftCnt j s * rightCnt j (n - j - s) =
        ∑ s ∈ Finset.Icc 2 (min (2 * j) (n - 3 * j)),
          ∑ l ∈ Finset.Icc (max 1 (s - j)) (s / 2),
            if sqfBit l && sqfBit (s - l) then rightCnt j (n - j - s) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [leftCnt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases sqfBit l <;> cases sqfBit (s - l) <;> simp
    rw [hprod_left]
    have hsigL :
        ∑ l ∈ Finset.Icc 1 (n / 3), ∑ k ∈ Finset.Icc 1 (n / 3), g l k =
        ∑ p ∈ (Finset.Icc 1 (n / 3)).sigma (fun _ => Finset.Icc 1 (n / 3)), g p.1 p.2 :=
      Finset.sum_sigma' (Finset.Icc 1 (n / 3)) (fun _ => Finset.Icc 1 (n / 3)) (fun l k => g l k)
    have hsigR :
        ∑ s ∈ Finset.Icc 2 (min (2 * j) (n - 3 * j)),
          ∑ l ∈ Finset.Icc (max 1 (s - j)) (s / 2),
            (if sqfBit l && sqfBit (s - l) then rightCnt j (n - j - s) else 0) =
        ∑ q ∈ (Finset.Icc 2 (min (2 * j) (n - 3 * j))).sigma (fun s => Finset.Icc (max 1 (s - j)) (s / 2)),
          if sqfBit q.2 && sqfBit (q.1 - q.2) then rightCnt j (n - j - q.1) else 0 :=
      Finset.sum_sigma' _ _ (fun s l => if sqfBit l && sqfBit (s - l) then rightCnt j (n - j - s) else 0)
    rw [hsigL, hsigR]
    let S1 := ((Finset.Icc 1 (n / 3)).sigma (fun _ => Finset.Icc 1 (n / 3))).filter
      (fun p => 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ j ∧ p.1 + p.2 ≤ n - 3 * j ∧ 3 * j ≤ n)
    have hS1 :
        ∑ p ∈ (Finset.Icc 1 (n / 3)).sigma (fun _ => Finset.Icc 1 (n / 3)), g p.1 p.2 =
        ∑ p ∈ S1, if sqfBit p.1 && sqfBit p.2 then rightCnt j (n - j - (p.1 + p.2)) else 0 := by
      rw [Finset.sum_filter]
    rw [hS1]
    refine Finset.sum_nbij'
      (fun p => ⟨p.1 + p.2, p.1⟩)
      (fun q => ⟨q.2, q.1 - q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff, max_le_iff]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff, max_le_iff] at hq
      simp only [S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, by omega, by omega⟩
    · intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
      cases p with
      | mk p1 p2 =>
        dsimp only at hp ⊢
        congr 1
        omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff, max_le_iff] at hq
      cases q with
      | mk q1 q2 =>
        dsimp only at hq ⊢
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro p hp
      simp only [S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
      have hsub : p.1 + p.2 - p.1 = p.2 := by omega
      simp [hsub]
  · simp only [hsj]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
    simp [f3, hsj]

private lemma a_eq_aFast (n : ℕ) (hn : n ≤ 196) : a n = aFast n := by
  rw [a_eq_aFactored n hn, aFactored_eq_aFast n hn]

private lemma sumTree_65_split (f : ℕ → ℕ) :
    sumTree f 65 7 1 =
      sumTree f 65 2 1 + sumTree f 65 2 5 + sumTree f 65 2 9 + sumTree f 65 2 13 +
      sumTree f 65 2 17 + sumTree f 65 2 21 + sumTree f 65 2 25 + sumTree f 65 2 29 +
      sumTree f 65 2 33 + sumTree f 65 2 37 + sumTree f 65 2 41 + sumTree f 65 2 45 +
      sumTree f 65 2 49 + sumTree f 65 2 53 + sumTree f 65 2 57 + sumTree f 65 2 61 +
      sumTree f 65 2 65 := by
  have h0 : sumTree f 65 5 65 = sumTree f 65 2 65 := by
    simp [sumTree]
  have h65 : sumTree f 65 6 65 = sumTree f 65 2 65 := by
    simp [sumTree]
  have h1 : sumTree f 65 7 1 = sumTree f 65 6 1 + sumTree f 65 6 65 := by simp [sumTree]
  rw [h1, h65]
  have h2 : sumTree f 65 6 1 = sumTree f 65 5 1 + sumTree f 65 5 33 := by simp [sumTree]
  have h3a : sumTree f 65 5 1 = sumTree f 65 4 1 + sumTree f 65 4 17 := by simp [sumTree]
  have h3b : sumTree f 65 5 33 = sumTree f 65 4 33 + sumTree f 65 4 49 := by simp [sumTree]
  have h4a : sumTree f 65 4 1 = sumTree f 65 3 1 + sumTree f 65 3 9 := by simp [sumTree]
  have h4b : sumTree f 65 4 17 = sumTree f 65 3 17 + sumTree f 65 3 25 := by simp [sumTree]
  have h4c : sumTree f 65 4 33 = sumTree f 65 3 33 + sumTree f 65 3 41 := by simp [sumTree]
  have h4d : sumTree f 65 4 49 = sumTree f 65 3 49 + sumTree f 65 3 57 := by simp [sumTree]
  have h5a : sumTree f 65 3 1 = sumTree f 65 2 1 + sumTree f 65 2 5 := by simp [sumTree]
  have h5b : sumTree f 65 3 9 = sumTree f 65 2 9 + sumTree f 65 2 13 := by simp [sumTree]
  have h5c : sumTree f 65 3 17 = sumTree f 65 2 17 + sumTree f 65 2 21 := by simp [sumTree]
  have h5d : sumTree f 65 3 25 = sumTree f 65 2 25 + sumTree f 65 2 29 := by simp [sumTree]
  have h5e : sumTree f 65 3 33 = sumTree f 65 2 33 + sumTree f 65 2 37 := by simp [sumTree]
  have h5f : sumTree f 65 3 41 = sumTree f 65 2 41 + sumTree f 65 2 45 := by simp [sumTree]
  have h5g : sumTree f 65 3 49 = sumTree f 65 2 49 + sumTree f 65 2 53 := by simp [sumTree]
  have h5h : sumTree f 65 3 57 = sumTree f 65 2 57 + sumTree f 65 2 61 := by simp [sumTree]
  rw [h2, h3a, h3b, h4a, h4b, h4c, h4d, h5a, h5b, h5c, h5d, h5e, h5f, h5g, h5h]
  ring

private lemma c195_1 : sumTree (jTermFast 195) 65 2 1 = 866 := by rfl
private lemma c195_5 : sumTree (jTermFast 195) 65 2 5 = 8951 := by rfl
private lemma c195_9 : sumTree (jTermFast 195) 65 2 9 = 19761 := by rfl
private lemma c195_13 : sumTree (jTermFast 195) 65 2 13 = 60978 := by rfl
private lemma c195_17 : sumTree (jTermFast 195) 65 2 17 = 71317 := by rfl
private lemma c195_21 : sumTree (jTermFast 195) 65 2 21 = 162101 := by rfl
private lemma c195_25 : sumTree (jTermFast 195) 65 2 25 = 70434 := by rfl
private lemma c195_29 : sumTree (jTermFast 195) 65 2 29 = 261328 := by rfl
private lemma c195_33 : sumTree (jTermFast 195) 65 2 33 = 301855 := by rfl
private lemma c195_37 : sumTree (jTermFast 195) 65 2 37 = 299456 := by rfl
private lemma c195_41 : sumTree (jTermFast 195) 65 2 41 = 242259 := by rfl
private lemma c195_45 : sumTree (jTermFast 195) 65 2 45 = 105316 := by rfl
private lemma c195_49 : sumTree (jTermFast 195) 65 2 49 = 33609 := by rfl
private lemma c195_53 : sumTree (jTermFast 195) 65 2 53 = 40625 := by rfl
private lemma c195_57 : sumTree (jTermFast 195) 65 2 57 = 21754 := by rfl
private lemma c195_61 : sumTree (jTermFast 195) 65 2 61 = 2511 := by rfl
private lemma c195_65 : sumTree (jTermFast 195) 65 2 65 = 0 := by rfl

private lemma c196_1 : sumTree (jTermFast 196) 65 2 1 = 842 := by rfl
private lemma c196_5 : sumTree (jTermFast 196) 65 2 5 = 8676 := by rfl
private lemma c196_9 : sumTree (jTermFast 196) 65 2 9 = 19387 := by rfl
private lemma c196_13 : sumTree (jTermFast 196) 65 2 13 = 60153 := by rfl
private lemma c196_17 : sumTree (jTermFast 196) 65 2 17 = 69351 := by rfl
private lemma c196_21 : sumTree (jTermFast 196) 65 2 21 = 159164 := by rfl
private lemma c196_25 : sumTree (jTermFast 196) 65 2 25 = 70954 := by rfl
private lemma c196_29 : sumTree (jTermFast 196) 65 2 29 = 258235 := by rfl
private lemma c196_33 : sumTree (jTermFast 196) 65 2 33 = 299435 := by rfl
private lemma c196_37 : sumTree (jTermFast 196) 65 2 37 = 299450 := by rfl
private lemma c196_41 : sumTree (jTermFast 196) 65 2 41 = 244892 := by rfl
private lemma c196_45 : sumTree (jTermFast 196) 65 2 45 = 108804 := by rfl
private lemma c196_49 : sumTree (jTermFast 196) 65 2 49 = 33252 := by rfl
private lemma c196_53 : sumTree (jTermFast 196) 65 2 53 = 41858 := by rfl
private lemma c196_57 : sumTree (jTermFast 196) 65 2 57 = 24001 := by rfl
private lemma c196_61 : sumTree (jTermFast 196) 65 2 61 = 3125 := by rfl
private lemma c196_65 : sumTree (jTermFast 196) 65 2 65 = 0 := by rfl

private lemma aFast_195 : aFast 195 = 1703121 := by
  have h : aFast 195 = sumTree (jTermFast 195) 65 7 1 := rfl
  rw [h, sumTree_65_split, c195_1, c195_5, c195_9, c195_13, c195_17, c195_21, c195_25,
      c195_29, c195_33, c195_37, c195_41, c195_45, c195_49, c195_53, c195_57, c195_61, c195_65]

private lemma aFast_196 : aFast 196 = 1701579 := by
  have h : aFast 196 = sumTree (jTermFast 196) 65 7 1 := rfl
  rw [h, sumTree_65_split, c196_1, c196_5, c196_9, c196_13, c196_17, c196_21, c196_25,
      c196_29, c196_33, c196_37, c196_41, c196_45, c196_49, c196_53, c196_57, c196_61, c196_65]

theorem result : ¬ (type_of% @OMA.S_oeis_a308843.main) := by
  intro h
  have h48 := h 48 (by omega)
  have h195 : a 195 = 1703121 := by rw [a_eq_aFast 195 (by omega), aFast_195]
  have h196 : a 196 = 1701579 := by rw [a_eq_aFast 196 (by omega), aFast_196]
  have h1 : 4 * 48 + 3 = 195 := by norm_num
  have h2 : 4 * 48 + 4 = 196 := by norm_num
  rw [h1, h2, h195, h196] at h48
  omega

end OMA.A308843Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308843.main) :=
  OMA.A308843Disproof.result
