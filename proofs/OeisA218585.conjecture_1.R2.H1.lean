import OMAReductions.R_OeisA218585_conjecture_1_R2

-- Step OeisA218585.conjecture_1.R2.H1: hypothesis H1 of reduction OeisA218585.conjecture_1.R2
-- Credit: @walterreade

namespace OeisA218585C1H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrime10000 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 101, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime10000_sound (n : ℕ) (hn : n ≤ 10000) (h : isPrime10000 n = true) : n.Prime := by
  simp only [isPrime10000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt101 : n.minFac < 101 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt101 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def witnesses : List ℕ :=
  [1, 1, 1, 2, 1, 1, 0, 1, 3, 2, 5, 1, 3, 1, 1, 5, 1, 3, 3, 1, 1, 2, 7, 1, 3, 5, 1, 2, 7, 3, 3, 7, 1, 3, 7, 4, 5, 1, 3, 3, 1, 4, 5, 4, 3, 5, 5, 4, 9, 1, 3, 2, 5, 1, 9, 4, 1, 3, 1, 3, 5, 1, 7, 2, 5, 1, 9, 5, 1, 2, 1, 3, 11, 2, 1, 2, 1, 1, 11, 1, 7, 6, 5, 7, 5, 4, 3, 12, 1, 1, 9, 2, 3, 2, 5, 3, 3, 4, 1]

private def checkAll : Bool :=
  (List.range 99).all (fun i =>
    let n := i + 2
    if n == 8 then true
    else
      let x := witnesses.getD i 0
      let y := n - x
      let v := x ^ 2 + x * y + y ^ 2
      1 ≤ x && x ≤ n / 2 && v ≤ 10000 && isPrime10000 v)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA218585C1H1

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h2 h100 hn8
  have hall := OeisA218585C1H1.checkAll_ok
  unfold OeisA218585C1H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (n - 2) (List.mem_range.mpr (by omega))
  have hn_eq : n - 2 + 2 = n := by omega
  have hne8 : (n == 8) = false := beq_false_of_ne hn8
  dsimp only at h
  rw [hn_eq, hne8] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hx1, hxle⟩, hv10⟩, hv_isp⟩
  set x := OeisA218585C1H1.witnesses.getD (n - 2) 0
  have hv_prime : Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) :=
    OeisA218585C1H1.isPrime10000_sound _ hv10 hv_isp
  unfold OeisA218585.a
  dsimp only
  have hterm : 1 ≤ (if Nat.Prime (x ^ 2 + x * (n - x) + (n - x) ^ 2) then 1 else 0) := by
    simp [hv_prime]
  have hsum := Finset.single_le_sum (f := fun k => if Nat.Prime (k ^ 2 + k * (n - k) + (n - k) ^ 2) then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hx1, hxle⟩)
  omega
