import OMAReductions.R_oeis_a000926_R1_H2_R1

namespace OeisA000926H1

private lemma not_idoneal_prog {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hge : a * b + (a + b) * (b + 1) ≤ n)
    (hmod : (n - a * b) % (a + b) = 0) : ¬ OMA.S_oeis_a000926.IsIdoneal n := by
  intro ⟨_, hno⟩
  set c := (n - a * b) / (a + b)
  have hab_pos : 0 < a + b := by omega
  have hsub : (b + 1) * (a + b) ≤ n - a * b := by
    have hcomm : (b + 1) * (a + b) = (a + b) * (b + 1) := mul_comm _ _
    omega
  have hbc : b < c := by
    have hle : b + 1 ≤ c := (Nat.le_div_iff_mul_le hab_pos).mpr hsub
    omega
  have hmul : (a + b) * c = n - a * b :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hne : n = a * b + b * c + c * a := by
    have h1 : n = a * b + (a + b) * c := by omega
    rw [h1]
    ring
  exact hno ⟨a, b, c, ha, hab, hbc, hne⟩

private def hitsPair (n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 * p.2 + (p.1 + p.2) * (p.2 + 1) ≤ n) &&
  ((n - p.1 * p.2) % (p.1 + p.2) == 0)

private def knownSub : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93]

private def knownAllList : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]

private lemma mem_knownIdoneal_of_mem_list {n : ℕ} (h : n ∈ knownAllList) :
    n ∈ OMA.S_oeis_a000926.knownIdoneal := by
  have hiff : n ∈ OMA.S_oeis_a000926.knownIdoneal ↔ n ∈ knownAllList := by
    simp [OMA.S_oeis_a000926.knownIdoneal, knownAllList]
  exact hiff.mpr h

private lemma knownSub_subset :
    knownSub.all (fun x => knownAllList.any (· == x)) = true := by
  decide

private lemma mem_knownIdoneal_of_mem_knownSub {n : ℕ} (h : n ∈ knownSub) :
    n ∈ OMA.S_oeis_a000926.knownIdoneal := by
  have h1 := List.all_eq_true.mp knownSub_subset n h
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨y, hy, hye⟩
  rw [beq_iff_eq.mp hye] at hy
  exact mem_knownIdoneal_of_mem_list hy

private def pairs : List (ℕ × ℕ) :=
  [
  (1, 6), (2, 5), (2, 6), (3, 4)
]

private lemma pairs_valid :
    pairs.all (fun p => decide (0 < p.1) && decide (p.1 < p.2)) = true := by
  decide

private lemma pairs_sound {n : ℕ} (h : pairs.any (hitsPair n) = true) :
    ¬ OMA.S_oeis_a000926.IsIdoneal n := by
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp_mem, hp_hit⟩
  have hval := List.all_eq_true.mp pairs_valid p hp_mem
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
  unfold hitsPair at hp_hit
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_hit
  exact not_idoneal_prog hval.1 hval.2 hp_hit.1 hp_hit.2


private def checkOne (n : ℕ) : Bool :=
  ((n % 3 == 2) && decide (11 ≤ n)) ||
  ((n % 4 == 3) && decide (19 ≤ n)) ||
  ((n % 5 == 4) && decide (29 ≤ n)) ||
  ((n % 5 == 1) && decide (26 ≤ n)) ||
  knownSub.any (· == n) || pairs.any (hitsPair n)

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => f lo && checkRange f (lo + 1) len

private lemma checkRange_sound (f : ℕ → Bool) :
    ∀ (len lo : ℕ), checkRange f lo len = true →
      ∀ n, lo ≤ n → n < lo + len → f n = true := by
  intro len
  induction len with
  | zero => intro lo _ n h1 h2; omega
  | succ len ih =>
    intro lo hchk n h1 h2
    simp only [checkRange, Bool.and_eq_true] at hchk
    by_cases heq : n = lo
    · subst heq; exact hchk.1
    · exact ih (lo + 1) hchk.2 n (by omega) (by omega)

private lemma chk0 : checkRange checkOne 1 100 = true := by decide

private lemma all_checked (n : ℕ) (hlo : 0 < n) (hhi : n ≤ 100) : checkOne n = true := by
  exact checkRange_sound checkOne 100 1 chk0 n (by omega) (by omega)

end OeisA000926H1

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1.H1 := by
  intro n hlo hhi hkn h3 h4 h54 h51
  have hchk := OeisA000926H1.all_checked n hlo hhi
  unfold OeisA000926H1.checkOne at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((((hm3 | hm4) | hm54) | hm51) | hmem) | hpair
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm3
    exact absurd hm3 h3
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm4
    exact absurd hm4 h4
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm54
    exact absurd hm54 h54
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm51
    exact absurd hm51 h51
  · rw [List.any_eq_true] at hmem
    rcases hmem with ⟨x, hx, hxe⟩
    rw [beq_iff_eq.mp hxe] at hx
    exact absurd (OeisA000926H1.mem_knownIdoneal_of_mem_knownSub hx) hkn
  · exact OeisA000926H1.pairs_sound hpair
