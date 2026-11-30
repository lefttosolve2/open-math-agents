import OMAStatements.S_mo_43774

namespace Mo43774Proof

open OMA.S_mo_43774

def sqrtLE : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if (k + 1) * (k + 1) ≤ m then k + 1 else sqrtLE k m

private lemma sqrtLE_eq_sqrt (k m : ℕ) (h : Nat.sqrt m ≤ k) : sqrtLE k m = Nat.sqrt m := by
  induction k with
  | zero => simp [sqrtLE]; omega
  | succ k ih =>
    unfold sqrtLE
    split_ifs with hle
    · have h1 : k + 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr hle
      omega
    · apply ih
      by_contra hlt
      have heq : Nat.sqrt m = k + 1 := by omega
      have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      rw [heq] at hsq
      exact hle hsq

private lemma sqrtLE_le (k m : ℕ) : sqrtLE k m ≤ k := by
  induction k with
  | zero => simp [sqrtLE]
  | succ k ih =>
    unfold sqrtLE
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

private lemma sqrtLE_sq_eq_iff (k m : ℕ) :
    sqrtLE k m * sqrtLE k m = m ↔ ∃ d ≤ k, d * d = m := by
  constructor
  · intro h
    exact ⟨sqrtLE k m, sqrtLE_le k m, h⟩
  · rintro ⟨d, hdk, rfl⟩
    have hsqrt : Nat.sqrt (d * d) = d := Nat.sqrt_eq d
    rw [sqrtLE_eq_sqrt k (d * d) (by omega), hsqrt]

def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

private lemma finset_sum_range_eq (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, f i = sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => rw [Finset.sum_range_succ, sumRange, ih]

def countSqInt (s : ℕ) (rem : ℤ) : ℕ :=
  if rem < 0 then 0
  else if rem = 0 then 1
  else
    let d := sqrtLE s rem.toNat
    if d * d = rem.toNat then 2 else 0

def countSqOdd (s : ℕ) (rem : ℤ) : ℕ :=
  if rem ≤ 0 then 0
  else
    let d := sqrtLE s rem.toNat
    if d * d = rem.toNat ∧ d % 2 = 1 then 2 else 0

private lemma card_filter_sq_eq (s : ℕ) (rem : ℤ) :
    ((Finset.range (2 * s + 1)).filter (fun c : ℕ => ((c : ℤ) - s) ^ 2 = rem)).card =
      countSqInt s rem := by
  unfold countSqInt
  dsimp only
  split_ifs with hlt heq hd
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have hnn : 0 ≤ ((c : ℤ) - s) ^ 2 := sq_nonneg _
    omega
  · subst heq
    have hset : (Finset.range (2 * s + 1)).filter (fun c : ℕ => ((c : ℤ) - s) ^ 2 = 0) = {s} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, sq_eq_zero_iff]
      constructor
      · intro ⟨_, hc⟩; omega
      · intro rfl; exact ⟨by omega, by omega⟩
    rw [hset, Finset.card_singleton]
  · set d := sqrtLE s rem.toNat
    have hds : d ≤ s := sqrtLE_le s rem.toNat
    have hpos : 0 < rem := by omega
    have htoNat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg (by omega)
    have hdpos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hd
      omega
    have hset : (Finset.range (2 * s + 1)).filter (fun c : ℕ => ((c : ℤ) - s) ^ 2 = rem) =
        {s - d, s + d} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hc, hce⟩
        have hce2 : ((c : ℤ) - s) ^ 2 = (d : ℤ) ^ 2 := by
          rw [hce, ← htoNat, ← hd]
          push_cast; ring
        have hpm : (c : ℤ) - s = d ∨ (c : ℤ) - s = -(d : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hce2
        omega
      · intro h
        rcases h with rfl | rfl
        · refine ⟨by omega, ?_⟩
          have hsub : ((s - d : ℕ) : ℤ) - s = -(d : ℤ) := by omega
          rw [hsub, neg_sq, ← htoNat, ← hd]
          push_cast; ring
        · refine ⟨by omega, ?_⟩
          have hadd : ((s + d : ℕ) : ℤ) - s = (d : ℤ) := by omega
          rw [hadd, ← htoNat, ← hd]
          push_cast; ring
    rw [hset, Finset.card_pair (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hce
    rw [Finset.mem_range] at hc
    have hpos : 0 < rem := by omega
    have htoNat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg (by omega)
    set k := ((c : ℤ) - s).natAbs
    have hk_sq : k * k = rem.toNat := by
      have h1 : (k : ℤ) ^ 2 = ((c : ℤ) - s) ^ 2 := Int.natAbs_sq _
      rw [hce, ← htoNat] at h1
      have h2 : (k * k : ℤ) = (rem.toNat : ℤ) := by nlinarith
      exact_mod_cast h2
    have hks : k ≤ s := by omega
    exact hd ((sqrtLE_sq_eq_iff s rem.toNat).mpr ⟨k, hks, hk_sq⟩)

private lemma card_filter_sq_odd_eq (s : ℕ) (rem : ℤ) :
    ((Finset.range (2 * s + 1)).filter
      (fun c : ℕ => ((c : ℤ) - s) % 2 = 1 ∧ ((c : ℤ) - s) ^ 2 = rem)).card =
      countSqOdd s rem := by
  unfold countSqOdd
  dsimp only
  split_ifs with hle hd
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ ⟨hmod, hsq⟩
    have hnn : 0 ≤ ((c : ℤ) - s) ^ 2 := sq_nonneg _
    have h0 : ((c : ℤ) - s) ^ 2 = 0 := by omega
    have hcs : (c : ℤ) - s = 0 := sq_eq_zero_iff.mp h0
    omega
  · set d := sqrtLE s rem.toNat
    rcases hd with ⟨hsq, hdodd⟩
    have hds : d ≤ s := sqrtLE_le s rem.toNat
    have hpos : 0 < rem := by omega
    have htoNat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg (by omega)
    have hdpos : 0 < d := by omega
    have hset : (Finset.range (2 * s + 1)).filter
        (fun c : ℕ => ((c : ℤ) - s) % 2 = 1 ∧ ((c : ℤ) - s) ^ 2 = rem) =
        {s - d, s + d} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hc, _, hce⟩
        have hce2 : ((c : ℤ) - s) ^ 2 = (d : ℤ) ^ 2 := by
          rw [hce, ← htoNat, ← hsq]
          push_cast; ring
        have hpm : (c : ℤ) - s = d ∨ (c : ℤ) - s = -(d : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hce2
        omega
      · intro h
        rcases h with rfl | rfl
        · have hsub : ((s - d : ℕ) : ℤ) - s = -(d : ℤ) := by omega
          refine ⟨by omega, by omega, ?_⟩
          rw [hsub, neg_sq, ← htoNat, ← hsq]
          push_cast; ring
        · have hadd : ((s + d : ℕ) : ℤ) - s = (d : ℤ) := by omega
          refine ⟨by omega, by omega, ?_⟩
          rw [hadd, ← htoNat, ← hsq]
          push_cast; ring
    rw [hset, Finset.card_pair (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc ⟨hmod, hce⟩
    rw [Finset.mem_range] at hc
    have hpos : 0 < rem := by omega
    have htoNat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg (by omega)
    set k := ((c : ℤ) - s).natAbs
    have hk_sq : k * k = rem.toNat := by
      have h1 : (k : ℤ) ^ 2 = ((c : ℤ) - s) ^ 2 := Int.natAbs_sq _
      rw [hce, ← htoNat] at h1
      have h2 : (k * k : ℤ) = (rem.toNat : ℤ) := by nlinarith
      exact_mod_cast h2
    have hks : k ≤ s := by omega
    have hkodd : k % 2 = 1 := by omega
    have hdk : sqrtLE s rem.toNat = k := by
      rw [← hk_sq, sqrtLE_eq_sqrt s (k * k) (by rw [Nat.sqrt_eq]; exact hks), Nat.sqrt_eq]
    exact hd ⟨by rw [hdk, hk_sq], by rw [hdk]; exact hkodd⟩

def rIntFast (n : ℕ) : ℕ :=
  let s := sqrtLE n n
  sumRange (2 * s + 1) fun a =>
    sumRange (2 * s + 1) fun b =>
      countSqInt s ((n : ℤ) - 2 * ((a : ℤ) - s) ^ 2 - ((b : ℤ) - s) ^ 2)

def rHalfFast (n : ℕ) : ℕ :=
  let s := sqrtLE (4 * n) (4 * n)
  sumRange (2 * s + 1) fun a =>
    if ((a : ℤ) - s) % 2 = 1 then
      sumRange (2 * s + 1) fun b =>
        if ((b : ℤ) - s) % 2 = 1 then
          countSqOdd s (4 * (n : ℤ) - 2 * ((a : ℤ) - s) ^ 2 - ((b : ℤ) - s) ^ 2)
        else 0
    else 0

private lemma rInt_eq_fast (n : ℕ) : rInt n = rIntFast n := by
  unfold rInt rIntFast
  have hs : sqrtLE n n = Nat.sqrt n := sqrtLE_eq_sqrt n n (Nat.sqrt_le_self n)
  rw [hs]
  set s := Nat.sqrt n
  simp only [Finset.card_filter, Finset.sum_product, ← finset_sum_range_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.card_filter, ← card_filter_sq_eq]
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor <;> (intro ⟨hc, h⟩; exact ⟨hc, by linarith⟩)

private lemma rHalf_eq_fast (n : ℕ) : rHalf n = rHalfFast n := by
  unfold rHalf rHalfFast
  have hs : sqrtLE (4 * n) (4 * n) = Nat.sqrt (4 * n) :=
    sqrtLE_eq_sqrt (4 * n) (4 * n) (Nat.sqrt_le_self (4 * n))
  rw [hs]
  set s := Nat.sqrt (4 * n)
  simp only [Finset.card_filter, Finset.sum_product, ← finset_sum_range_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [← Finset.card_filter, ← card_filter_sq_odd_eq]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hc, _, _, hmc, heq⟩; exact ⟨hc, hmc, by linarith⟩
      · intro ⟨hc, hmc, heq⟩; exact ⟨hc, ha, hb, hmc, by linarith⟩
    · simp [hb]
  · simp [ha]

private lemma r_eq_fast (n : ℕ) : r n = rIntFast n + rHalfFast n := by
  rw [r, rInt_eq_fast, rHalf_eq_fast]

end Mo43774Proof

theorem OMA.solution : type_of% @OMA.S_mo_43774.main := by
  have h : (List.range 20).map (fun i => OMA.S_mo_43774.r (i + 1)) =
      (List.range 20).map (fun i => Mo43774Proof.rIntFast (i + 1) + Mo43774Proof.rHalfFast (i + 1)) := by
    congr 1
    funext i
    exact Mo43774Proof.r_eq_fast (i + 1)
  rw [h]
  rfl
