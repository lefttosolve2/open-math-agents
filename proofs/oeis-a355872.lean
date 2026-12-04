import OMAStatements.S_oeis_a355872

/-!
Proof of all three conjectures (plus the stronger mod-16 theorem) on OEIS A355872.

1. Existence: since `(-X)^(n^2)` for `n ≥ 1` and `X^4` shift coefficients by at least `1`,
   the `r`-th coefficient of the RHS depends only on `A.coeff j` for `j < r`, so structural
   recursion on prefix lists builds `A : PowerSeries ℤ` satisfying `SatisfiesA355872 A`.
2. Parity (`2 ∣ A.coeff r` for all `r`): immediate by strong induction on `r`, since every
   term on the RHS is either `2`, `0`, or a sum of products involving `A.coeff j` (`j < r`).
3. Mod 16: since `2 ∣ A.coeff j` for all `j`, `A = 2 * B` for `B := PowerSeries.mk (fun j => A.coeff j / 2)`.
   Therefore for every `e ≥ 4`, `A ^ e = 2 ^ e * B ^ e` has all coefficients divisible by `16`.
   Since `(n - 1)^2 ≥ 4` for `n ≥ 3` and `(m + 1)^2 ≥ 4` for `m ≥ 1`, both tail sums vanish mod `16`,
   leaving `A.coeff r ≡ (if r = 1 then 2 else 0) - (X^4 * A).coeff r (mod 16)` for all `r`.
   By induction on `k`, `A.coeff (4 * k - 3) ≡ 2 * (-1)^(k - 1) (mod 16)`, which immediately
   implies `a(k) % 4 = 2`, `a(2k - 1) % 8 = 2`, and `a(2k) % 8 = 6`.
-/

namespace A355872Proof

open Finset PowerSeries OMA.S_oeis_a355872

lemma u {A₁ A₂ B₁ B₂ : PowerSeries ℤ} {n : ℕ}
    (h1 : ∀ j ≤ n, A₁.coeff j = B₁.coeff j) (h2 : ∀ j ≤ n, A₂.coeff j = B₂.coeff j) :
    ∀ k ≤ n, (A₁ * A₂).coeff k = (B₁ * B₂).coeff k := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma t {A B : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, A.coeff j = B.coeff j) :
    ∀ e k : ℕ, k ≤ n → (A ^ e).coeff k = (B ^ e).coeff k := by
  intro e
  induction e with
  | zero => intro k _; simp
  | succ e ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact u ih h k hk

lemma b {s : ℕ} (F : PowerSeries ℤ) (r : ℕ) :
    ((-PowerSeries.X) ^ s * F).coeff r =
      if s ≤ r then (-1 : ℤ) ^ s * F.coeff (r - s) else 0 := by
  have h1 : (-PowerSeries.X : PowerSeries ℤ) ^ s = PowerSeries.C ((-1 : ℤ) ^ s) * PowerSeries.X ^ s := by
    rw [neg_eq_neg_one_mul, mul_pow]
    have : (-1 : PowerSeries ℤ) ^ s = PowerSeries.C ((-1 : ℤ) ^ s) := by simp
    rw [this]
  rw [h1, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

lemma d {A B : PowerSeries ℤ} {r s e : ℕ}
    (hs : 1 ≤ s) (h : ∀ j < r, A.coeff j = B.coeff j) :
    ((-PowerSeries.X) ^ s * A ^ e).coeff r = ((-PowerSeries.X) ^ s * B ^ e).coeff r := by
  rw [b, b]
  split_ifs with hle
  · congr 1
    exact t (fun j hj => h j (by omega)) e (r - s) le_rfl
  · rfl

private noncomputable def c : ℕ → List ℤ
  | 0 => []
  | r + 1 =>
    let L := c r
    let bv : ℤ :=
      if r = 0 then 0
      else
        let g : PowerSeries ℤ := PowerSeries.mk fun j => L.getD j 0
        (if r = 1 then (2 : ℤ) else 0) -
        (PowerSeries.X ^ 4 * g).coeff r -
        (∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * g ^ ((n - 1) ^ 2)).coeff r) -
        (∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * g ^ ((m + 1) ^ 2)).coeff r)
    L ++ [bv]

lemma l (n : ℕ) : (c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [c, ih]

lemma v : ∀ (n j : ℕ), j < n →
    (c n).getD j 0 = (c (j + 1)).getD j 0 := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · rfl
    · simp only [c, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [l]; exact hlt)]
      exact ih j hlt

private noncomputable def x (r : ℕ) : ℤ :=
  (c (r + 1)).getD r 0

lemma w : ∃ A : PowerSeries ℤ, SatisfiesA355872 A := by
  let A : PowerSeries ℤ := PowerSeries.mk x
  have h0 : A.coeff 0 = 0 := by
    rw [PowerSeries.coeff_mk]
    unfold x
    simp [c]
  refine ⟨A, h0, fun r => ?_⟩
  cases r with
  | zero =>
    have h1 : Finset.Icc 3 0 = ∅ := by decide
    have h2 : Finset.Icc 1 0 = ∅ := by decide
    rw [h0, if_neg (by decide : (0 : ℕ) ≠ 1), PowerSeries.coeff_X_pow_mul',
      if_neg (by decide : ¬ 4 ≤ 0), h1, h2]
    simp
  | succ r' =>
    set r := r' + 1
    rw [PowerSeries.coeff_mk]
    unfold x
    have bu : (c r).length = r := l r
    have bp : (c (r + 1)).getD r 0 =
        let g : PowerSeries ℤ := PowerSeries.mk fun j => (c r).getD j 0
        (if r = 1 then (2 : ℤ) else 0) -
        (PowerSeries.X ^ 4 * g).coeff r -
        (∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * g ^ ((n - 1) ^ 2)).coeff r) -
        (∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * g ^ ((m + 1) ^ 2)).coeff r) := by
      simp [c, List.getD_eq_getElem?_getD, bu, show r ≠ 0 by omega]
    rw [bp]
    let g : PowerSeries ℤ := PowerSeries.mk fun j => (c r).getD j 0
    have bg : ∀ j < r, g.coeff j = A.coeff j := by
      intro j hj
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact v r j hj
    have bw : (PowerSeries.X ^ 4 * g).coeff r = (PowerSeries.X ^ 4 * A).coeff r := by
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · exact bg (r - 4) (by omega)
      · rfl
    have bd : ∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * g ^ ((n - 1) ^ 2)).coeff r =
        ∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * A ^ ((n - 1) ^ 2)).coeff r := by
      apply Finset.sum_congr rfl
      intro n hn; rw [Finset.mem_Icc] at hn
      exact d (by nlinarith) bg
    have bc : ∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * g ^ ((m + 1) ^ 2)).coeff r =
        ∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * A ^ ((m + 1) ^ 2)).coeff r := by
      apply Finset.sum_congr rfl
      intro m hm; rw [Finset.mem_Icc] at hm
      exact d (by nlinarith) bg
    change (if r = 1 then (2 : ℤ) else 0) - (PowerSeries.X ^ 4 * g).coeff r - _ - _ = _
    rw [bw, bd, bc]

lemma f {A : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, (2 : ℤ) ∣ A.coeff j) :
    ∀ e k : ℕ, 1 ≤ e → k ≤ n → (2 : ℤ) ∣ (A ^ e).coeff k := by
  intro e
  induction e with
  | zero => intro k he _; omega
  | succ e ih =>
    intro k _ hk
    cases e with
    | zero => simpa using h k hk
    | succ e' =>
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Finset.dvd_sum
      intro p hp
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact dvd_mul_of_dvd_right (h p.2 (by omega)) _

lemma ba {A : PowerSeries ℤ} (hA : SatisfiesA355872 A) :
    ∀ r : ℕ, (2 : ℤ) ∣ A.coeff r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [hA.2 r]
    have h1 : (2 : ℤ) ∣ (if r = 1 then (2 : ℤ) else 0) := by split_ifs <;> decide
    have h2 : (2 : ℤ) ∣ (PowerSeries.X ^ 4 * A).coeff r := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · exact ih (r - 4) (by omega)
      · exact dvd_zero 2
    have h3 : (2 : ℤ) ∣ ∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * A ^ ((n - 1) ^ 2)).coeff r := by
      apply Finset.dvd_sum
      intro n hn; rw [Finset.mem_Icc] at hn
      rw [b]
      split_ifs with hle
      · have bt : 1 ≤ n ^ 2 := by nlinarith
        have bz : 1 ≤ n - 1 := by omega
        have br : 1 ≤ (n - 1) ^ 2 := by nlinarith
        exact dvd_mul_of_dvd_right
          (f (fun j hj => ih j (by omega)) ((n - 1) ^ 2) (r - n ^ 2) br le_rfl) _
      · exact dvd_zero 2
    have h4 : (2 : ℤ) ∣ ∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * A ^ ((m + 1) ^ 2)).coeff r := by
      apply Finset.dvd_sum
      intro m hm; rw [Finset.mem_Icc] at hm
      rw [b]
      split_ifs with hle
      · have bt : 1 ≤ m ^ 2 := by nlinarith
        have br : 1 ≤ (m + 1) ^ 2 := by nlinarith
        exact dvd_mul_of_dvd_right
          (f (fun j hj => ih j (by omega)) ((m + 1) ^ 2) (r - m ^ 2) br le_rfl) _
      · exact dvd_zero 2
    exact dvd_sub (dvd_sub (dvd_sub h1 h2) h3) h4

lemma o {A : PowerSeries ℤ} (h2 : ∀ j : ℕ, (2 : ℤ) ∣ A.coeff j)
    {e : ℕ} (he : 4 ≤ e) (r : ℕ) : (16 : ℤ) ∣ (A ^ e).coeff r := by
  let B : PowerSeries ℤ := PowerSeries.mk fun j => A.coeff j / 2
  have bx : A = PowerSeries.C (2 : ℤ) * B := by
    ext j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Int.mul_ediv_cancel' (h2 j)]
  rw [bx, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  have bj : (16 : ℤ) ∣ (2 : ℤ) ^ e := by
    rw [show e = 4 + (e - 4) by omega, pow_add]; exact dvd_mul_right 16 _
  exact dvd_mul_of_dvd_left bj _

lemma y {A : PowerSeries ℤ} (hA : SatisfiesA355872 A) (r : ℕ) :
    (16 : ℤ) ∣ (A.coeff r - ((if r = 1 then (2 : ℤ) else 0) - (PowerSeries.X ^ 4 * A).coeff r)) := by
  have h2 := ba hA
  have bd : (16 : ℤ) ∣ ∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * A ^ ((n - 1) ^ 2)).coeff r := by
    apply Finset.dvd_sum
    intro n hn; rw [Finset.mem_Icc] at hn
    rw [b]
    split_ifs
    · have bq : 4 ≤ (n - 1) ^ 2 := by
        have : 2 ≤ n - 1 := by omega
        nlinarith
      exact dvd_mul_of_dvd_right (o h2 bq _) _
    · exact dvd_zero 16
  have bc : (16 : ℤ) ∣ ∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * A ^ ((m + 1) ^ 2)).coeff r := by
    apply Finset.dvd_sum
    intro m hm; rw [Finset.mem_Icc] at hm
    rw [b]
    split_ifs
    · have bq : 4 ≤ (m + 1) ^ 2 := by nlinarith
      exact dvd_mul_of_dvd_right (o h2 bq _) _
    · exact dvd_zero 16
  have bs : A.coeff r - ((if r = 1 then (2 : ℤ) else 0) - (PowerSeries.X ^ 4 * A).coeff r) =
      -((∑ n ∈ Finset.Icc 3 r, ((-PowerSeries.X) ^ (n ^ 2) * A ^ ((n - 1) ^ 2)).coeff r) +
        (∑ m ∈ Finset.Icc 1 r, ((-PowerSeries.X) ^ (m ^ 2) * A ^ ((m + 1) ^ 2)).coeff r)) := by
    have := hA.2 r; linarith
  rw [bs]
  exact (dvd_add bd bc).neg_right

lemma i {A : PowerSeries ℤ} (hA : SatisfiesA355872 A) :
    ∀ k : ℕ, 1 ≤ k → A.coeff (4 * k - 3) ≡ 2 * (-1 : ℤ) ^ (k - 1) [ZMOD 16] := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h := y hA 1
    rw [if_pos rfl, PowerSeries.coeff_X_pow_mul', if_neg (by decide : ¬ 4 ≤ 1), sub_zero] at h
    exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using h.neg_right)
  | succ k hk ih =>
    have h := y hA (4 * (k + 1) - 3)
    rw [if_neg (by omega), zero_sub, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      show 4 * (k + 1) - 3 - 4 = 4 * k - 3 by omega] at h
    have bn : A.coeff (4 * (k + 1) - 3) ≡ -A.coeff (4 * k - 3) [ZMOD 16] := by
      rw [Int.modEq_iff_dvd]
      have : -A.coeff (4 * k - 3) - A.coeff (4 * (k + 1) - 3) =
          -(A.coeff (4 * (k + 1) - 3) - -A.coeff (4 * k - 3)) := by ring
      rw [this]
      exact h.neg_right
    have bk : -A.coeff (4 * k - 3) ≡ -(2 * (-1 : ℤ) ^ (k - 1)) [ZMOD 16] := ih.neg
    have bo : -(2 * (-1 : ℤ) ^ (k - 1)) = 2 * (-1 : ℤ) ^ (k + 1 - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
    rw [bo] at bk
    exact bn.trans bk

theorem bm : type_of% @OMA.S_oeis_a355872.main := by
  refine ⟨w, fun A hA k hk => ?_⟩
  have bj := i hA k hk
  have bb := i hA (2 * k - 1) (by omega)
  have z := i hA (2 * k) (by omega)
  have bi : (-1 : ℤ) ^ (k - 1) = 1 ∨ (-1 : ℤ) ^ (k - 1) = -1 := by
    rcases Nat.even_or_odd (k - 1) with hev | hodd
    · left; exact hev.neg_one_pow
    · right; exact hodd.neg_one_pow
  have bf : (-1 : ℤ) ^ (2 * k - 1 - 1) = 1 := by
    have : Even (2 * k - 1 - 1) := ⟨k - 1, by omega⟩
    exact this.neg_one_pow
  have be : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
    have : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    exact this.neg_one_pow
  refine ⟨?_, ?_, ?_, bj⟩
  · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp bj
    rcases bi with h1 | hm1 <;> omega
  · rw [bf, mul_one] at bb
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp bb
    omega
  · rw [be] at z
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp z
    omega

end A355872Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a355872.main :=
  A355872Proof.bm
