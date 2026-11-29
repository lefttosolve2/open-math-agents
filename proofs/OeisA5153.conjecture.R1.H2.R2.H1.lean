import OMAReductions.R_OeisA5153_conjecture_R1_H2_R2

namespace OMA.A5153Certificate

private def divisors : ℕ := 8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000

set_option maxRecDepth 10000 in
private theorem factorial_eq : Nat.factorial 65 = divisors := by rfl

private theorem prime_of_check {p : ℕ} (hp : 1 < p) (hmax : p ≤ 4310)
    (h : Nat.gcd p divisors = 1) : p.Prime := by
  rw [← factorial_eq] at h
  by_contra hnp
  have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp h
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hlarge : 66 ^ 2 ≤ p.minFac ^ 2 :=
    Nat.pow_le_pow_left (show 66 ≤ p.minFac by omega) 2
  norm_num at hlarge
  omega

private def primeCheck (n : ℕ) : Bool :=
  if n ≤ 65 then decide n.Prime else decide (n ≤ 4310 ∧ n.gcd divisors = 1)

private theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    exact prime_of_check (by omega) hmax hgcd

private def hit (n k : ℕ) : Bool :=
  if n = 1719 then true
  else if k < 16 then primeCheck (n - 2 ^ k)
  else primeCheck (n - 3 * 2 ^ ((k - 16) + 1))

private theorem forbidden {n k : ℕ} (hne : n ≠ 1719) (h : hit n k = true)
    (hno : ∀ j : ℕ, ¬ (n - 2 ^ j).Prime ∧ ¬ (n - 3 * 2 ^ (j + 1)).Prime) : False := by
  unfold hit at h
  rw [if_neg hne] at h
  by_cases hk : k < 16
  · rw [if_pos hk] at h
    exact (hno k).1 (primeCheck_sound h)
  · rw [if_neg hk] at h
    exact (hno (k - 16)).2 (primeCheck_sound h)

private def checkBlock (start : ℕ) (codes : List ℕ) : Bool :=
  (codes.zipIdx start).all (fun (k, i) => hit (3 + 2 * i) k)

private theorem block_sound {start : ℕ} {codes : List ℕ} (h : checkBlock start codes = true)
    (i : ℕ) (hi : i < codes.length) : ∃ k, hit (3 + 2 * (start + i)) k = true := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact ⟨codes[i], hrows i hi⟩

-- Each entry names an exponent for one of the two prime differences.

private theorem block0 : checkBlock 0 [0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 4, 1, 1, 2, 3, 1, 2, 1, 1, 2, 1, 2, 4, 1, 2, 4, 1, 1, 2, 3, 1, 2, 1, 1, 2, 3, 1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4, 4, 18, 1] = true := by
  decide +kernel

private theorem block64 : checkBlock 64 [2, 1, 2, 6, 1, 1, 2, 3, 3, 17, 1, 1, 2, 3, 1, 2, 5, 1, 2, 1, 2, 4, 1, 2, 4, 1, 1, 2, 3, 3, 6, 1, 1, 2, 1, 1, 2, 3, 3, 4, 5, 1, 2, 7, 3, 6, 5, 1, 2, 1, 1, 2, 1, 2, 4, 1, 1, 2, 3, 3, 17, 1, 2, 4] = true := by
  decide +kernel

private theorem block128 : checkBlock 128 [1, 2, 6, 1, 2, 8, 1, 1, 2, 3, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 5, 6, 7, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4, 4, 18, 1, 2, 16, 1, 2, 5, 3, 4, 1, 1, 2, 1, 2, 8, 1, 2, 4, 3, 1, 2, 16, 1, 2, 5, 1, 2, 1] = true := by
  decide +kernel

private theorem block192 : checkBlock 192 [2, 4, 1, 2, 4, 3, 1, 2, 1, 2, 8, 3, 1, 2, 5, 3, 8, 1, 1, 2, 3, 3, 6, 1, 1, 2, 3, 1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4, 4, 1, 2, 6, 3, 1, 2, 1, 2, 6, 3, 1, 2, 1, 2, 16, 1, 2] = true := by
  decide +kernel

private theorem block256 : checkBlock 256 [4, 3, 4, 6, 1, 1, 2, 3, 3, 8, 5, 4, 4, 5, 1, 2, 7, 1, 2, 5, 3, 4, 1, 2, 4, 1, 2, 8, 1, 1, 2, 3, 1, 2, 9, 3, 4, 1, 2, 4, 1, 2, 16, 1, 1, 2, 3, 1, 2, 9, 1, 2, 1, 1, 2, 3, 3, 4, 5, 1, 2, 7, 3, 6] = true := by
  decide +kernel

private theorem block320 : checkBlock 320 [1, 1, 2, 1, 2, 8, 1, 2, 4, 1, 1, 2, 3, 3, 6, 5, 1, 2, 1, 2, 6, 1, 2, 4, 3, 1, 2, 7, 3, 18, 1, 2, 4, 3, 1, 2, 5, 3, 8, 1, 2, 4, 3, 1, 2, 5, 1, 2, 9, 1, 2, 1, 2, 4, 3, 1, 2, 16, 1, 2, 1, 2, 4, 3] = true := by
  decide +kernel

private theorem block384 : checkBlock 384 [1, 2, 1, 2, 8, 3, 5, 4, 7, 1, 2, 5, 3, 6, 1, 2, 4, 3, 6, 17, 1, 1, 2, 3, 3, 6, 1, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 8, 6, 5, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4, 4, 18, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4] = true := by
  decide +kernel

private theorem block448 : checkBlock 448 [4, 7, 4, 18, 18, 1, 2, 1, 2, 6, 3, 1, 2, 7, 3, 8, 1, 2, 4, 3, 1, 2, 1, 2, 6, 1, 2, 4, 1, 2, 16, 3, 4, 8, 7, 1, 2, 1, 2, 16, 1, 2, 4, 1, 2, 8, 3, 1, 2, 16, 1, 2, 5, 3, 4, 5, 1, 2, 1, 2, 16, 1, 1, 2] = true := by
  decide +kernel

private theorem block512 : checkBlock 512 [3, 3, 6, 1, 1, 2, 3, 1, 2, 5, 3, 4, 1, 1, 2, 3, 3, 6, 1, 1, 2, 3, 1, 2, 7, 3, 4, 5, 5, 4, 18, 1, 2, 1, 1, 2, 1, 2, 4, 1, 2, 4, 1, 2, 6, 3, 1, 2, 5, 1, 2, 5, 1, 2, 5, 3, 4, 5, 8, 4, 7, 5, 6, 1] = true := by
  decide +kernel

private theorem block576 : checkBlock 576 [1, 2, 3, 3, 8, 1, 2, 4, 3, 1, 2, 7, 3, 6, 1, 2, 4, 1, 2, 6, 1, 2, 16, 3, 1, 2, 16, 3, 18, 5, 1, 2, 1, 2, 8, 1, 2, 4, 1, 1, 2, 3, 1, 2, 16, 3, 4, 5, 1, 2, 5, 3, 20, 1, 2, 4, 3, 5, 17, 9, 4, 6, 1, 1] = true := by
  decide +kernel

private theorem block640 : checkBlock 640 [2, 1, 2, 8, 1, 1, 2, 3, 1, 2, 1, 1, 2, 1, 2, 4, 3, 4, 4, 1, 1, 2, 3, 1, 2, 5, 3, 4, 5, 6, 4, 7, 6, 8, 5, 5, 6, 7, 5, 6, 1, 2, 6, 1, 2, 8, 1, 2, 8, 3, 1, 2, 7, 3, 6, 5, 9, 4, 5, 1, 2, 5, 3, 8] = true := by
  decide +kernel

private theorem block704 : checkBlock 704 [1, 2, 4, 3, 7, 10, 9, 1, 2, 1, 1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 1, 1, 2, 3, 1, 2, 5, 3, 4, 5, 1, 2, 16, 3, 10, 1, 1, 2, 1, 1, 2, 1, 2, 4, 1, 2, 4, 3, 4, 6, 1, 2, 6, 3, 5, 6, 1, 2, 16, 3, 1, 2, 7] = true := by
  decide +kernel

private theorem block768 : checkBlock 768 [3, 19, 5, 1, 2, 16, 1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 1, 2, 8, 3, 1, 2, 1, 2, 16, 3, 10, 4, 19, 1, 2, 1, 2, 6, 1, 1, 2, 1, 2, 16, 1, 1, 2, 3, 1, 2, 5, 3, 4, 1, 2, 4, 3, 6, 17, 5, 4, 8, 19, 1, 2, 9, 1] = true := by
  decide +kernel

private theorem block832 : checkBlock 832 [2, 1, 1, 2, 3, 3, 4, 7, 4, 4, 7, 5, 6, 9, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 0, 6, 1, 1, 2, 3, 3, 6, 1, 2, 4, 3, 1, 2, 7, 1, 2, 5, 1, 2, 16, 1, 2, 5, 3, 4, 9, 5, 4, 18, 1, 2, 16, 1, 2, 1, 1, 2] = true := by
  decide +kernel

private theorem block896 : checkBlock 896 [3, 3, 4, 9, 1, 2, 16, 3, 6, 1, 2, 4, 3, 5, 6, 1, 2, 16, 3, 1, 2, 7, 3, 6, 5, 10, 4, 1, 2, 6, 3, 8, 17, 7, 1, 2, 16, 1, 2, 1, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 5, 10, 1, 2, 10, 1, 2, 8, 1, 2, 8, 3] = true := by
  decide +kernel

private theorem block960 : checkBlock 960 [4, 6, 19, 4, 6, 1, 1, 2, 3, 3, 6, 5, 4, 4, 1, 1, 2, 3, 3, 10, 5, 4, 4, 20, 6, 18, 1, 2, 8, 1, 2, 16, 3, 1, 2, 9, 1, 2, 1, 1, 2, 1, 2, 4, 3, 1, 2, 7, 1, 2, 9, 3, 4, 1, 1, 2, 3, 3, 8, 1, 2, 4, 3, 5] = true := by
  decide +kernel

private theorem block1024 : checkBlock 1024 [6, 11, 1, 2, 5, 3, 6, 1, 2, 4, 1, 2, 6, 3, 4, 6, 1, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 9, 10, 1, 1, 2, 3, 3, 8, 7, 4, 4, 1, 1, 2, 3, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 1, 2, 7, 3, 21, 5, 5, 4] = true := by
  decide +kernel

private theorem block1088 : checkBlock 1088 [9, 1, 2, 5, 3, 8, 7, 5, 4, 7, 11, 6, 18, 1, 2, 1, 2, 16, 1, 2, 4, 3, 1, 2, 7, 3, 18, 9, 5, 4, 1, 1, 2, 1, 2, 8, 3, 1, 2, 7, 3, 10, 17, 7, 4, 1, 1, 2, 1, 2, 16, 3, 1, 2, 11, 1, 2, 16, 1, 2, 1, 2, 4, 3] = true := by
  decide +kernel

private theorem block1152 : checkBlock 1152 [6, 4, 1, 1, 2, 3, 3, 10, 9, 4, 4, 5, 6, 6, 1, 2, 8, 1, 1, 2, 3, 1, 2, 1, 2, 4, 1, 2, 4, 3, 4, 8, 5, 1, 2, 16, 1, 2, 1, 1, 2, 3, 1, 2, 1, 2, 4, 1, 2, 4, 3, 4, 6, 1, 2, 8, 1, 2, 10, 1, 2, 16, 3, 4] = true := by
  decide +kernel

private theorem block1216 : checkBlock 1216 [6, 7, 1, 2, 1, 2, 6, 1, 2, 4, 3, 4, 8, 1, 2, 16, 3, 1, 2, 5, 1, 2, 1, 2, 4, 3, 6, 4, 5, 4, 8, 11, 5, 6, 21, 1, 2, 5, 3, 10, 9, 7, 4, 7, 1, 2, 7, 3, 6, 1, 2, 4, 3, 1, 2, 1, 2, 8, 1, 1, 2, 3, 1, 2] = true := by
  decide +kernel

private theorem block1280 : checkBlock 1280 [5, 3, 4, 7, 5, 4, 5, 10, 19, 1, 2, 6, 3, 5, 10, 1, 1, 2, 3, 3, 6, 7, 4, 4, 1, 2, 6, 3, 1, 2, 1, 2, 8, 3, 7, 4, 1, 2, 8, 3, 6, 8, 11, 1, 2, 5, 3, 6, 1, 1, 2, 1, 2, 16, 3, 1, 2, 7, 1, 2, 16, 1, 2, 1] = true := by
  decide +kernel

private theorem block1344 : checkBlock 1344 [1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 1, 1, 2, 3, 1, 2, 5, 3, 4, 1, 1, 2, 3, 3, 6, 1, 2, 4, 3, 1, 2, 1, 2, 8, 3, 5, 4, 11, 1, 2, 5, 3, 6, 1, 2, 4, 3, 7, 17, 1, 1, 2, 3, 1, 2, 1, 1, 2, 3, 3, 4, 7, 4] = true := by
  decide +kernel

private theorem block1408 : checkBlock 1408 [4, 1, 2, 10, 3, 5, 6, 5, 1, 2, 1, 2, 16, 1, 2, 4, 3, 1, 2, 7, 1, 2, 1, 2, 4, 3, 10, 4, 5, 4, 21, 1, 2, 10, 3, 1, 2, 5, 3, 6, 1, 2, 4, 1, 2, 16, 1, 2, 6, 3, 1, 2, 9, 3, 8, 1, 2, 4, 3, 10, 8, 1, 2, 8] = true := by
  decide +kernel

private theorem block1472 : checkBlock 1472 [3, 5, 6, 9, 1, 2, 1, 2, 8, 1, 2, 4, 1, 1, 2, 3, 3, 6, 17, 4, 4, 5, 6, 18, 5, 8, 20, 1, 1, 2, 3, 3, 10, 1, 2, 4, 3, 1, 2, 1, 2, 16, 3, 5, 4, 7, 1, 2, 1, 2, 8, 3, 1, 2, 5, 3, 8, 9, 1, 2, 7, 1, 2, 5] = true := by
  decide +kernel

private theorem block1536 : checkBlock 1536 [3, 4, 11, 1, 2, 1, 2, 8, 1, 2, 4, 3, 4, 6, 9, 4, 8, 11, 1, 2, 5, 3, 20, 1, 1, 2, 3, 3, 6, 9, 4, 4, 1, 2, 6, 3, 6, 17, 5, 4, 10, 11, 8, 10, 20, 1, 2, 1, 1, 2, 3, 3, 4, 17, 1, 2, 16, 1, 2, 1, 2, 4, 3, 5] = true := by
  decide +kernel

private theorem block1600 : checkBlock 1600 [4, 1, 2, 8, 1, 2, 16, 3, 1, 2, 1, 2, 6, 3, 1, 2, 5, 3, 19, 5, 9, 4, 7, 5, 6, 1, 1, 2, 1, 1, 2, 3, 3, 4, 11, 1, 2, 11, 3, 6, 5, 5, 4, 5, 5, 6, 7, 7, 19, 1, 1, 2, 3, 1, 2, 9, 1, 2, 7, 1, 2, 1, 2, 4] = true := by
  decide +kernel

private theorem block1664 : checkBlock 1664 [1, 1, 2, 3, 3, 17, 17, 1, 2, 1, 2, 16, 3, 7, 4, 1, 1, 2, 3, 3, 6, 1, 1, 2, 3, 3, 6, 7, 4, 4, 1, 1, 2, 3, 3, 10, 5, 4, 4, 1, 2, 10, 1, 2, 8, 3, 4, 6, 7, 4, 18, 22, 1, 2, 5, 3, 8, 5, 7, 4, 1, 2, 6, 3] = true := by
  decide +kernel

private theorem block1728 : checkBlock 1728 [1, 2, 1, 1, 2, 1, 1, 2, 3, 3, 4, 5, 4, 4, 7, 5, 10, 1, 2, 6, 3, 1, 2, 16, 3, 8, 9, 1, 2, 7, 1, 2, 5, 3, 4, 1, 1, 2, 1, 2, 16, 1, 1, 2, 3, 1, 2, 9, 3, 4, 1, 1, 2, 3, 3, 8, 5, 1, 2, 7, 3, 6, 1, 1] = true := by
  decide +kernel

private theorem block1792 : checkBlock 1792 [2, 3, 3, 6, 1, 2, 4, 3, 5, 6, 11, 1, 2, 5, 1, 2, 1, 2, 4, 1, 2, 4, 3, 1, 2, 16, 1, 2, 16, 1, 2, 5, 3, 4, 5, 6, 4, 1, 2, 16, 3, 5, 6, 1, 1, 2, 1, 2, 10, 3, 4, 4, 5, 1, 2, 16, 1, 2, 1, 2, 4, 3, 1, 2] = true := by
  decide +kernel

private theorem block1856 : checkBlock 1856 [9, 3, 8, 1, 2, 4, 3, 1, 2, 5, 1, 2, 16, 1, 2, 7, 3, 4, 5, 10, 4, 11, 5, 6, 1, 2, 8, 1, 1, 2, 3, 3, 17, 1, 2, 4, 3, 8, 6, 5, 1, 2, 1, 2, 6, 1, 2, 4, 3, 4, 8, 18, 4, 10, 1, 1, 2, 3, 3, 6, 1, 2, 4, 3] = true := by
  decide +kernel

private theorem block1920 : checkBlock 1920 [6, 17, 7, 1, 2, 1, 1, 2, 3, 3, 4, 1, 2, 4, 3, 8, 10, 18, 1, 2, 1, 2, 6, 3, 1, 2, 5, 3, 8, 9, 9, 4, 7, 1, 2, 1, 2, 6, 1, 1, 2, 1, 2, 8, 1, 1, 2, 3, 3, 6, 5, 1, 2, 1, 2, 6, 3, 8, 4, 5, 4, 8, 18, 1] = true := by
  decide +kernel

private theorem block1984 : checkBlock 1984 [2, 9, 3, 10, 5, 6, 4, 20, 6, 8, 1, 2, 6, 3, 5, 17, 1, 1, 2, 1, 2, 16, 1, 2, 4, 1, 1, 2, 3, 1, 2, 5, 3, 4, 5, 9, 4, 5, 7, 8, 1, 1, 2, 3, 1, 2, 16, 3, 4, 9, 6, 4, 1, 2, 8, 1, 2, 6, 3, 4, 6, 1, 1, 2] = true := by
  decide +kernel

private theorem block2048 : checkBlock 2048 [3, 1, 2, 5, 3, 4, 5, 1, 2, 7, 3, 6, 5, 5, 4, 1, 1, 2, 1, 2, 12, 1, 2, 4, 3, 4, 17, 18, 1, 2, 1, 1, 2, 3, 3, 4, 5, 4, 4, 7, 1, 2, 9, 3, 8, 5, 5, 4, 20, 6, 8, 7, 1, 2, 7, 3, 10, 1, 2, 4, 1, 1, 2, 3] = true := by
  decide +kernel

private theorem block2112 : checkBlock 2112 [3, 17, 1, 1, 2, 3, 3, 6, 1, 1, 2, 3, 3, 10, 1, 2, 4, 1, 1, 2, 3, 3, 17, 1, 1, 2, 3, 3, 6, 1, 2, 4, 1, 2, 6, 3, 1, 2, 5, 3, 6, 9] = true := by
  decide +kernel

private theorem coverage (i : ℕ) (hi : i < 2154) :
    ∃ k : ℕ, hit (3 + 2 * i) k = true := by
  by_cases h1088 : i < 1088
  ·
    by_cases h512 : i < 512
    ·
      by_cases h256 : i < 256
      ·
        by_cases h128 : i < 128
        ·
          by_cases h64 : i < 64
          ·
            obtain ⟨k, hk⟩ := block_sound block0 (i - 0) (by change i - 0 < 64; omega)
            have he : 0 + (i - 0) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block64 (i - 64) (by change i - 64 < 64; omega)
            have he : 64 + (i - 64) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h192 : i < 192
          ·
            obtain ⟨k, hk⟩ := block_sound block128 (i - 128) (by change i - 128 < 64; omega)
            have he : 128 + (i - 128) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block192 (i - 192) (by change i - 192 < 64; omega)
            have he : 192 + (i - 192) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
      ·
        by_cases h384 : i < 384
        ·
          by_cases h320 : i < 320
          ·
            obtain ⟨k, hk⟩ := block_sound block256 (i - 256) (by change i - 256 < 64; omega)
            have he : 256 + (i - 256) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block320 (i - 320) (by change i - 320 < 64; omega)
            have he : 320 + (i - 320) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h448 : i < 448
          ·
            obtain ⟨k, hk⟩ := block_sound block384 (i - 384) (by change i - 384 < 64; omega)
            have he : 384 + (i - 384) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block448 (i - 448) (by change i - 448 < 64; omega)
            have he : 448 + (i - 448) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
    ·
      by_cases h768 : i < 768
      ·
        by_cases h640 : i < 640
        ·
          by_cases h576 : i < 576
          ·
            obtain ⟨k, hk⟩ := block_sound block512 (i - 512) (by change i - 512 < 64; omega)
            have he : 512 + (i - 512) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block576 (i - 576) (by change i - 576 < 64; omega)
            have he : 576 + (i - 576) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h704 : i < 704
          ·
            obtain ⟨k, hk⟩ := block_sound block640 (i - 640) (by change i - 640 < 64; omega)
            have he : 640 + (i - 640) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block704 (i - 704) (by change i - 704 < 64; omega)
            have he : 704 + (i - 704) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
      ·
        by_cases h896 : i < 896
        ·
          by_cases h832 : i < 832
          ·
            obtain ⟨k, hk⟩ := block_sound block768 (i - 768) (by change i - 768 < 64; omega)
            have he : 768 + (i - 768) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block832 (i - 832) (by change i - 832 < 64; omega)
            have he : 832 + (i - 832) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h960 : i < 960
          ·
            obtain ⟨k, hk⟩ := block_sound block896 (i - 896) (by change i - 896 < 64; omega)
            have he : 896 + (i - 896) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            by_cases h1024 : i < 1024
            ·
              obtain ⟨k, hk⟩ := block_sound block960 (i - 960) (by change i - 960 < 64; omega)
              have he : 960 + (i - 960) = i := by omega
              rw [he] at hk
              exact ⟨k, hk⟩
            ·
              obtain ⟨k, hk⟩ := block_sound block1024 (i - 1024) (by change i - 1024 < 64; omega)
              have he : 1024 + (i - 1024) = i := by omega
              rw [he] at hk
              exact ⟨k, hk⟩
  ·
    by_cases h1600 : i < 1600
    ·
      by_cases h1344 : i < 1344
      ·
        by_cases h1216 : i < 1216
        ·
          by_cases h1152 : i < 1152
          ·
            obtain ⟨k, hk⟩ := block_sound block1088 (i - 1088) (by change i - 1088 < 64; omega)
            have he : 1088 + (i - 1088) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1152 (i - 1152) (by change i - 1152 < 64; omega)
            have he : 1152 + (i - 1152) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h1280 : i < 1280
          ·
            obtain ⟨k, hk⟩ := block_sound block1216 (i - 1216) (by change i - 1216 < 64; omega)
            have he : 1216 + (i - 1216) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1280 (i - 1280) (by change i - 1280 < 64; omega)
            have he : 1280 + (i - 1280) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
      ·
        by_cases h1472 : i < 1472
        ·
          by_cases h1408 : i < 1408
          ·
            obtain ⟨k, hk⟩ := block_sound block1344 (i - 1344) (by change i - 1344 < 64; omega)
            have he : 1344 + (i - 1344) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1408 (i - 1408) (by change i - 1408 < 64; omega)
            have he : 1408 + (i - 1408) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h1536 : i < 1536
          ·
            obtain ⟨k, hk⟩ := block_sound block1472 (i - 1472) (by change i - 1472 < 64; omega)
            have he : 1472 + (i - 1472) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1536 (i - 1536) (by change i - 1536 < 64; omega)
            have he : 1536 + (i - 1536) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
    ·
      by_cases h1856 : i < 1856
      ·
        by_cases h1728 : i < 1728
        ·
          by_cases h1664 : i < 1664
          ·
            obtain ⟨k, hk⟩ := block_sound block1600 (i - 1600) (by change i - 1600 < 64; omega)
            have he : 1600 + (i - 1600) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1664 (i - 1664) (by change i - 1664 < 64; omega)
            have he : 1664 + (i - 1664) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h1792 : i < 1792
          ·
            obtain ⟨k, hk⟩ := block_sound block1728 (i - 1728) (by change i - 1728 < 64; omega)
            have he : 1728 + (i - 1728) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1792 (i - 1792) (by change i - 1792 < 64; omega)
            have he : 1792 + (i - 1792) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
      ·
        by_cases h1984 : i < 1984
        ·
          by_cases h1920 : i < 1920
          ·
            obtain ⟨k, hk⟩ := block_sound block1856 (i - 1856) (by change i - 1856 < 64; omega)
            have he : 1856 + (i - 1856) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            obtain ⟨k, hk⟩ := block_sound block1920 (i - 1920) (by change i - 1920 < 64; omega)
            have he : 1920 + (i - 1920) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
        ·
          by_cases h2048 : i < 2048
          ·
            obtain ⟨k, hk⟩ := block_sound block1984 (i - 1984) (by change i - 1984 < 64; omega)
            have he : 1984 + (i - 1984) = i := by omega
            rw [he] at hk
            exact ⟨k, hk⟩
          ·
            by_cases h2112 : i < 2112
            ·
              obtain ⟨k, hk⟩ := block_sound block2048 (i - 2048) (by change i - 2048 < 64; omega)
              have he : 2048 + (i - 2048) = i := by omega
              rw [he] at hk
              exact ⟨k, hk⟩
            ·
              obtain ⟨k, hk⟩ := block_sound block2112 (i - 2112) (by change i - 2112 < 42; omega)
              have he : 2112 + (i - 2112) = i := by omega
              rw [he] at hk
              exact ⟨k, hk⟩

private theorem practical20 : OeisA5153.A 20 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  interval_cases m
  · exact ⟨(∅ : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({2} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 2} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({4} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({5} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 5} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({2, 5} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 2, 5} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({4, 5} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({2, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 2, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({4, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({5, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 5, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({2, 5, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({1, 2, 5, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({4, 5, 10} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩
  · exact ⟨({20} : Finset ℕ), by rw [Finset.coe_subset]; decide, by decide⟩

theorem solve : OMA.R_OeisA5153_conjecture_R1_H2_R2.H1 := by
  intro n hn ho hno hhi
  by_cases he : n = 1719
  · subst n
    exact ⟨1699, 20, by decide +kernel, practical20, by decide⟩
  · have hodd := Nat.odd_iff.mp ho
    let i := (n - 3) / 2
    have hi : i < 2154 := by dsimp [i]; omega
    have hindex : 3 + 2 * i = n := by dsimp [i]; omega
    obtain ⟨k, hk⟩ := coverage i hi
    rw [hindex] at hk
    exact (forbidden he hk hno).elim

end OMA.A5153Certificate

theorem OMA.solution : OMA.R_OeisA5153_conjecture_R1_H2_R2.H1 :=
  OMA.A5153Certificate.solve
