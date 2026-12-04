import OMAReductions.R_oeis_a243374_R1

-- Step oeis-a243374.R1.H1: hypothesis H1 of reduction oeis-a243374.R1
-- Credit: @walterreade

open OMA.S_oeis_a243374

namespace OeisA243374H1

private def witnesses : List ℕ :=
  [0, 1, 0, 1, 0, 0, 0, 1, 0, 7, 0, 3, 0, 1, 0, 0, 0, 3, 0, 7, 0, 13, 0, 11, 0, 0, 0, 1, 0, 27, 0, 1, 0, 7, 0, 0, 0, 3, 0, 7, 0, 9, 0, 39, 0, 0, 0, 9, 0, 1, 0, 19, 0, 51, 0, 0, 0, 1, 0, 3, 0, 7, 0, 1, 0, 0, 0, 3, 0, 49, 0, 9, 0, 3, 0, 0, 0, 17, 0, 19, 0, 1, 0, 9, 0, 0, 0, 7, 0, 23, 0, 1, 0, 11, 0, 0, 0, 1, 0, 1, 0, 77, 0, 1, 0, 0, 0, 33, 0, 1, 0, 109, 0, 11, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 7, 0, 1, 0, 51, 0, 39, 0, 0, 0, 3, 0, 21, 0, 59, 0, 21, 0, 0, 0, 13, 0, 47, 0, 1, 0, 1, 0, 0, 0, 9, 0, 7, 0, 9, 0, 19, 0, 0, 0, 29, 0, 3, 0, 37, 0, 149, 0, 0, 0, 7, 0, 21, 0, 1, 0, 13, 0, 0, 0, 1, 0, 17, 0, 3, 0, 1, 0, 0, 0, 27, 0, 9, 0]

private def certPrimes : List ℕ :=
  [11, 13, 17, 31, 71, 79, 97, 113, 127, 131, 149, 157, 163, 173, 181, 191, 197, 199, 271, 311, 317, 337, 359, 367, 373, 397, 419, 479, 491, 571, 593, 617, 631, 673, 719, 733, 739, 761, 787, 811, 839, 877, 911, 941, 947, 971, 983, 991, 1031, 1091, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1171, 1181, 1187, 1193, 1213, 1231, 1277, 1291, 1321, 1373, 1511, 1531, 1579, 1597, 1619, 1693, 1777, 1811, 1871, 1913, 1931, 1951, 1979, 1999, 2113, 2311, 2389, 2729, 2927, 3119, 3121, 3137, 3169, 3191, 3943, 4339, 4969, 5119, 5153, 5351, 6949, 7127, 7159, 7177, 7717, 7919, 8923, 9157, 9161, 9199, 9311, 10177, 10733, 11113, 11311, 13147, 13151, 13183, 13339, 13921, 14159, 14321, 14713, 14947, 16319, 16729, 17137, 17189, 17921, 18313, 18917, 19163, 19727, 21139, 21143, 21179, 27197, 29167, 33107, 37171, 39133, 47149, 51131, 59141, 77101, 109111, 111109, 149173, 173149]

private lemma all_prime_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ x ∈ ps, x.Prime) :
    ∀ x ∈ p :: ps, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hp
  · exact hps x hx

private lemma certPrimes_prime : ∀ x ∈ certPrimes, x.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx
  cases hx

private def checkAll : Bool :=
  (List.range 200).all (fun i =>
    let n := i + 1
    let r := n % 10
    if r == 1 || r == 3 || r == 7 || r == 9 then
      let k := witnesses.getD n 0
      0 < k && certPrimes.contains (cat n k) && certPrimes.contains (cat k n)
    else true)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA243374H1

theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := by
  intro n hle hpos hmod
  have h := List.all_eq_true.mp OeisA243374H1.checkAll_ok (n - 1) (List.mem_range.mpr (by omega))
  have hneq : n - 1 + 1 = n := by omega
  dsimp only at h
  rw [hneq] at h
  have hcond : ((n % 10 == 1 || n % 10 == 3 || n % 10 == 7 || n % 10 == 9) = true) := by
    rcases hmod with hr | hr | hr | hr <;> simp [hr]
  rw [hcond] at h
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  rcases h with ⟨⟨hk0, hp1⟩, hp2⟩
  exact ⟨OeisA243374H1.witnesses.getD n 0, hk0,
    OeisA243374H1.certPrimes_prime _ hp1,
    OeisA243374H1.certPrimes_prime _ hp2⟩
