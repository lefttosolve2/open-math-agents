import OMAReductions.R_oeis_a303934_R1

-- Step oeis-a303934.R1.H1: hypothesis H1 of reduction oeis-a303934.R1
-- Credit: @walterreade

namespace OeisA303934H1

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(2, 0, 0), (3, 1, 0), (5, 1, 0), (7, 1, 0), (7, 2, 0), (11, 1, 0), (13, 1, 0), (13, 2, 0), (17, 1, 0), (19, 1, 0), (19, 2, 0), (23, 1, 0), (23, 2, 0), (23, 1, 1), (29, 1, 0), (31, 1, 0), (31, 2, 0), (31, 1, 1), (37, 1, 0), (37, 2, 0), (41, 1, 0), (43, 1, 0), (43, 2, 0), (47, 1, 0), (47, 2, 0), (47, 1, 1), (53, 1, 0), (53, 2, 0), (53, 1, 1), (59, 1, 0), (61, 1, 0), (61, 2, 0), (61, 1, 1), (67, 1, 0), (67, 2, 0), (71, 1, 0), (73, 1, 0), (73, 2, 0), (73, 1, 1), (79, 1, 0), (79, 2, 0), (83, 1, 0), (83, 2, 0), (83, 1, 1), (89, 1, 0), (89, 2, 0), (89, 1, 1), (61, 5, 1), (97, 1, 0), (97, 2, 0), (101, 1, 0), (103, 1, 0), (103, 2, 0), (107, 1, 0), (109, 1, 0), (109, 2, 0), (113, 1, 0), (113, 2, 0), (113, 1, 1), (109, 3, 1), (107, 4, 0), (113, 3, 1), (107, 4, 1), (127, 1, 0), (127, 2, 0), (131, 1, 0), (131, 2, 0), (131, 1, 1), (137, 1, 0), (139, 1, 0), (139, 2, 0), (139, 1, 1), (131, 4, 0), (137, 3, 1), (149, 1, 0), (151, 1, 0), (151, 2, 0), (151, 1, 1), (157, 1, 0), (157, 2, 0), (157, 1, 1), (163, 1, 0), (163, 2, 0), (167, 1, 0), (167, 2, 0), (167, 1, 1), (173, 1, 0), (173, 2, 0), (173, 1, 1), (179, 1, 0), (181, 1, 0), (181, 2, 0), (181, 1, 1), (173, 4, 0), (179, 3, 1), (191, 1, 0), (193, 1, 0), (193, 2, 0), (197, 1, 0), (199, 1, 0), (199, 2, 0), (199, 1, 1), (191, 4, 0), (197, 3, 1), (199, 3, 1), (211, 1, 0), (211, 2, 0), (211, 1, 1), (199, 4, 1), (193, 2, 2), (211, 3, 1), (223, 1, 0), (223, 2, 0), (227, 1, 0), (229, 1, 0), (229, 2, 0), (233, 1, 0), (233, 2, 0), (233, 1, 1), (239, 1, 0), (241, 1, 0), (241, 2, 0), (241, 1, 1), (233, 4, 0), (239, 3, 1), (251, 1, 0), (251, 2, 0), (251, 1, 1), (257, 1, 0), (257, 2, 0), (257, 1, 1), (263, 1, 0), (263, 2, 0), (263, 1, 1), (269, 1, 0), (271, 1, 0), (271, 2, 0), (271, 1, 1), (277, 1, 0), (277, 2, 0), (281, 1, 0), (283, 1, 0), (283, 2, 0), (283, 1, 1), (271, 4, 1), (281, 3, 1), (293, 1, 0), (293, 2, 0), (293, 1, 1), (281, 4, 1), (283, 4, 1), (293, 3, 1), (271, 5, 1), (307, 1, 0), (307, 2, 0), (311, 1, 0), (313, 1, 0), (313, 2, 0), (317, 1, 0), (317, 2, 0), (317, 1, 1), (313, 3, 1), (311, 4, 0), (317, 3, 1), (311, 4, 1), (331, 1, 0), (331, 2, 0), (331, 1, 1), (337, 1, 0), (337, 2, 0), (337, 1, 1), (317, 2, 2), (331, 4, 0), (347, 1, 0), (349, 1, 0), (349, 2, 0), (353, 1, 0), (353, 2, 0), (353, 1, 1), (359, 1, 0), (359, 2, 0), (359, 1, 1), (347, 4, 1), (367, 1, 0), (367, 2, 0), (367, 1, 1), (373, 1, 0), (373, 2, 0), (373, 1, 1), (379, 1, 0), (379, 2, 0), (383, 1, 0), (383, 2, 0), (383, 1, 1), (389, 1, 0), (389, 2, 0), (389, 1, 1), (271, 1, 3), (397, 1, 0), (397, 2, 0), (401, 1, 0), (401, 2, 0), (401, 1, 1), (397, 3, 1), (409, 1, 0), (409, 2, 0), (409, 1, 1), (401, 4, 0), (383, 5, 1), (419, 1, 0), (421, 1, 0), (421, 2, 0), (421, 1, 1), (409, 4, 1), (419, 3, 1), (431, 1, 0), (433, 1, 0), (433, 2, 0), (433, 1, 1), (439, 1, 0), (439, 2, 0), (443, 1, 0), (443, 2, 0), (443, 1, 1), (449, 1, 0), (449, 2, 0), (449, 1, 1), (421, 5, 1), (457, 1, 0), (457, 2, 0), (461, 1, 0), (463, 1, 0), (463, 2, 0), (467, 1, 0), (467, 2, 0), (467, 1, 1), (463, 3, 1), (461, 4, 0), (467, 3, 1), (479, 1, 0), (479, 2, 0), (479, 1, 1), (467, 4, 1), (487, 1, 0), (487, 2, 0), (491, 1, 0), (491, 2, 0), (491, 1, 1), (487, 3, 1), (499, 1, 0), (499, 2, 0), (503, 1, 0), (503, 2, 0), (503, 1, 1), (509, 1, 0), (509, 2, 0), (509, 1, 1), (461, 5, 2), (503, 4, 0), (509, 3, 1), (521, 1, 0), (523, 1, 0), (523, 2, 0), (523, 1, 1), (503, 2, 2), (521, 3, 1), (523, 3, 1), (521, 4, 0), (523, 4, 0), (521, 4, 1), (541, 1, 0), (541, 2, 0), (541, 1, 1), (547, 1, 0), (547, 2, 0), (547, 1, 1), (523, 3, 2), (541, 4, 0), (557, 1, 0), (557, 2, 0), (557, 1, 1), (563, 1, 0), (563, 2, 0), (563, 1, 1), (569, 1, 0), (571, 1, 0), (571, 2, 0), (571, 1, 1), (577, 1, 0), (577, 2, 0), (577, 1, 1), (569, 4, 0), (571, 4, 0), (587, 1, 0), (587, 2, 0), (587, 1, 1), (593, 1, 0), (593, 2, 0), (593, 1, 1)]

private def certSqfree : List ℕ :=
  [2, 3, 5, 7, 13, 17, 21, 29, 33, 37, 57, 127]

private lemma certSqfree_ok : ∀ s ∈ certSqfree, Squarefree s := by
  intro s hs
  simp only [certSqfree, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2).prime.squarefree
  · exact (by norm_num : Nat.Prime 3).prime.squarefree
  · exact (by norm_num : Nat.Prime 5).prime.squarefree
  · exact (by norm_num : Nat.Prime 7).prime.squarefree
  · exact (by norm_num : Nat.Prime 13).prime.squarefree
  · exact (by norm_num : Nat.Prime 17).prime.squarefree
  · exact Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩
  · exact (by norm_num : Nat.Prime 29).prime.squarefree
  · exact Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩
  · exact (by norm_num : Nat.Prime 37).prime.squarefree
  · exact Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 19).prime.squarefree⟩
  · exact (by norm_num : Nat.Prime 127).prime.squarefree

private def isPrime600 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma isPrime600_sound (n : ℕ) (hn : n ≤ 624) (h : isPrime600 n = true) : n.Prime := by
  simp only [isPrime600, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_false_iff_not] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    have h1 := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using h1
  have hq_le : n.minFac ≤ 24 := by nlinarith
  have hq_ne24 : n.minFac ≠ 24 := by intro h; rw [h] at hq_prime; norm_num at hq_prime
  have hq_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
    have hq2 := hq_prime.two_le
    interval_cases hq : n.minFac <;> first | decide | exact absurd hq_prime (by decide)
  rcases hall n.minFac hq_mem with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

-- Note: max p could be up to 599; let's check max p!
private def isPrime620 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private def checkAll : Bool :=
  (List.range 299).all (fun i =>
    let n := i + 2
    let w := witnesses.getD i (0, 0, 0)
    let p := w.1
    let k := w.2.1
    let m := w.2.2
    let s := 2 ^ k + 5 ^ m
    p ≤ 624 && isPrime600 p && certSqfree.contains s && 2 * n == p + 2 ^ k + 5 ^ m)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA303934H1

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hle hgt
  have hall := OeisA303934H1.checkAll_ok
  unfold OeisA303934H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (n - 2) (List.mem_range.mpr (by omega))
  have hn_eq : n - 2 + 2 = n := by omega
  simp only [hn_eq, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hp575, hp_isp⟩, hs_mem⟩, heq⟩
  refine ⟨(OeisA303934H1.witnesses.getD (n - 2) (0, 0, 0)).1,
    (OeisA303934H1.witnesses.getD (n - 2) (0, 0, 0)).2.1,
    (OeisA303934H1.witnesses.getD (n - 2) (0, 0, 0)).2.2,
    OeisA303934H1.isPrime600_sound _ hp575 hp_isp,
    OeisA303934H1.certSqfree_ok _ hs_mem,
    heq⟩
