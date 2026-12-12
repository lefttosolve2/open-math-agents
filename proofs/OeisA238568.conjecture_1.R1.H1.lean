import OMAReductions.R_OeisA238568_conjecture_1_R1

/-!
Zhi-Wei Sun's finite prime-count problem. The witnesses come from @dogaozden's
proof in #70627. @follperson with OpenAI Codex replaced the individual prime-count
derivations with a finite certificate that checks the witnesses directly.
-/
namespace OMA.SunPrimeWitnesses

private def witnesses : List ℕ := [1, 1, 3, 3, 2, 2, 4, 5, 6, 2, 1, 1, 6, 3, 3, 6, 1, 1, 3, 1, 4, 5, 14, 9, 2, 4, 3, 4, 2, 3, 1, 5, 5, 16, 6, 5, 2, 9, 29, 10, 2, 7, 2, 1, 3, 7, 6, 4, 5, 6, 1, 5, 3, 45, 14, 6, 34, 17, 1]

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 61 then decide n.Prime else Nat.beq (n.gcd 117288381359406970983270) 1

private lemma primeTest_iff (n : ℕ) (hn : n ≤ 3600) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h
  · simp
  rw [Nat.beq_eq, ← show primorial 61 = 117288381359406970983270 by decide]
  change n.Coprime (primorial 61) ↔ n.Prime
  constructor
  · intro co
    by_contra hp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hb : n.minFac ≤ 61 := by
      by_contra! big
      have lb : 62 ≤ n.minFac := by omega
      have square := Nat.pow_le_pow_left lb 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hq.dvd_primorial_iff.mpr hb)
    rw [co.gcd_eq_one] at hd
    exact hq.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_primorial_iff.mp hd))

private def segment (b k : ℕ) : ℕ := (List.range' b k).countP primeTest

private lemma segment_correct (b k : ℕ) (endpt : b+k ≤ 3600) :
    Nat.count Nat.Prime (b+k) = Nat.count Nat.Prime b + segment b k := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
    simp [segment, List.range'_1_concat, Nat.add_assoc, primeTest_iff (b+k) (by omega)]

private def checkpoints : Array ℕ := #[0, 18, 31, 43, 54, 66, 76, 86, 97, 105, 115, 126, 135, 145, 154, 162, 172, 181, 190, 198, 207, 217, 222, 233, 242, 251, 261, 269, 278, 283, 293, 299, 309, 318, 326, 333, 342, 350, 360, 367]
private def atBlock (b : ℕ) : ℕ := checkpoints[b]?.getD 0

private theorem block_checks : ∀ i : Fin 39,
    atBlock (i.val+1) = atBlock i.val + segment (64*i.val) 64 := by decide +kernel

private lemma block_correct (i : ℕ) (hi : i ≤ 39) : atBlock i = Nat.count Nat.Prime (64*i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := block_checks ⟨i, by omega⟩
    change atBlock (i+1) = atBlock i + segment (64*i) 64 at h
    rw [h, ih (by omega), Nat.mul_succ, segment_correct (64*i) 64 (by omega)]

private def lookup (x : ℕ) : ℕ :=
  atBlock (x/64) + segment (64*(x/64)) (x%64)

private lemma lookup_correct (x : ℕ) (hx : x ≤ 2500) : lookup x = Nat.count Nat.Prime x := by
  have decomp := Nat.div_add_mod x 64
  rw [lookup, block_correct _ (by omega), ← segment_correct _ _ (by omega), decomp]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ i : Fin 59,
    let n := i.val + 2
    let k := witnesses[i.val]?.getD 0
    1 ≤ k ∧ k < n ∧ k*n+1 ≤ 2500 ∧ primeTest (n^2-lookup (k*n+1)) = true := by decide +kernel

theorem covers : OMA.R_OeisA238568_conjecture_1_R1.H1 := by
  intro n lo hi
  let i : Fin 59 := ⟨n-2, by omega⟩
  have eqn : i.val+2 = n := by dsimp [i]; omega
  have h := verified i
  dsimp only at h
  rw [eqn] at h
  have hp := (primeTest_iff _ (by have hs := Nat.pow_le_pow_left hi 2; omega)).mp h.2.2.2
  rw [lookup_correct _ h.2.2.1] at hp
  exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1,h.2.1⟩,hp⟩⟩

end OMA.SunPrimeWitnesses

theorem OMA.solution : OMA.R_OeisA238568_conjecture_1_R1.H1 := OMA.SunPrimeWitnesses.covers
