import OMAStatements.S_oeis_a232724

/-!
Membership is an exact comparison between the largest prime of a number
and the largest prime of one less than the quotient by that prime.
Powers of two show that the indexing set is infinite.
-/

namespace OMA.R_oeis_a232724_R1

open OMA.S_oeis_a232724 (g P a)

private theorem g_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : g (m * n) = max (g m) (g n) := by
  simp only [g, Nat.primeFactors_mul hm hn, Finset.sup_union]

private theorem g_prime {p : ℕ} (hp : p.Prime) : g p = p := by
  simp [g, hp.primeFactors]

private theorem g_mem {n : ℕ} (hn : 1 < n) : g n ∈ n.primeFactors := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.mpr hn) id
  simpa only [g, he, id_eq] using hp

private theorem g_le (n : ℕ) : g n ≤ n :=
  Finset.sup_le (fun _ hp => Nat.le_of_mem_primeFactors hp)

private theorem sub_factor (p t : ℕ) : p * t - p = p * (t - 1) := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]

private theorem member_mul {p t : ℕ} (hp : p.Prime) (ht : 1 < t) (hle : g t ≤ p) :
    P (p * t) ↔ p < g (t - 1) := by
  have hg : g (p * t) = p := by rw [g_mul hp.ne_zero (by omega), g_prime hp, max_eq_left hle]
  rw [P, hg, sub_factor, g_mul hp.ne_zero (by omega), g_prime hp]
  exact ⟨fun h => (lt_max_iff.mp h).resolve_left (lt_irrefl _), fun h => h.trans_le (le_max_right _ _)⟩

private def FactorWitness (k : ℕ) : Prop := ∃ p t : ℕ,
  p.Prime ∧ 1 < t ∧ k = p * t ∧ g t ≤ p ∧ p < g (t - 1)

/-- A term is a prime times a smooth quotient whose predecessor has a larger prime factor. -/
theorem member_iff (k : ℕ) : P k ↔ FactorWitness k := by
  constructor
  · intro hk
    have hlarge : 1 < k := by
      by_contra! he
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [P, g] at hk
    have hg := g_mem hlarge
    have hp := Nat.prime_of_mem_primeFactors hg
    obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hg
    have htne : t ≠ 0 := by intro h; simp [h] at ht; omega
    have htgt : 1 < t := by
      by_contra! he
      have ht1 : t = 1 := by omega
      have hkg : k = g k := by simpa only [ht1, Nat.mul_one] using ht
      unfold P at hk
      rw [← hkg, Nat.sub_self] at hk
      simp [g] at hk
    have hg' := g_mul hp.ne_zero htne
    rw [g_prime hp, ← ht] at hg'
    have hle : g t ≤ g k := (le_max_right _ _).trans_eq hg'.symm
    exact ⟨g k, t, hp, htgt, ht, hle, (member_mul hp htgt hle).mp (ht ▸ hk)⟩
  · rintro ⟨p, t, hp, ht, rfl, hle, hu⟩
    exact (member_mul hp ht hle).mpr hu

/-- A term must exceed the square of its largest prime factor by more than that prime. -/
theorem smooth_bound {k : ℕ} (hk : P k) : g k ^ 2 + g k < k := by
  obtain ⟨p, t, hp, ht, rfl, hle, hu⟩ := (member_iff k).mp hk
  have he : g (p * t) = p := by rw [g_mul hp.ne_zero (by omega), g_prime hp, max_eq_left hle]
  have hpt : p + 1 < t := by have := hu.trans_le (g_le (t - 1)); omega
  rw [he, pow_two, ← Nat.mul_add_one]
  exact Nat.mul_lt_mul_of_pos_left hpt hp.pos

private theorem powers_two_mem (j : ℕ) : P (2 ^ (j + 3)) := by
  let t := 2 ^ (j + 2)
  have ht : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j + 2)
  have hd : 2 ∣ t := by
    change 2 ∣ 2 ^ (j + 2)
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']
    exact dvd_mul_right _ _
  have ht2 : g t = 2 := by
    change (Nat.primeFactors (2 ^ (j + 2))).sup id = 2
    rw [Nat.primeFactors_pow _ (by omega), Nat.prime_two.primeFactors, Finset.sup_singleton, id_eq]
  have hgt : 2 < g (t - 1) := by
    have hp := Nat.prime_of_mem_primeFactors (g_mem (show 1 < t - 1 by omega))
    have hdiv := Nat.dvd_of_mem_primeFactors (g_mem (show 1 < t - 1 by omega))
    have := hp.two_le
    by_contra! h
    have hg : g (t - 1) = 2 := by omega
    rw [hg] at hdiv
    omega
  have he : 2 ^ (j + 3) = 2 * t := by
    change 2 ^ ((j + 2) + 1) = 2 * 2 ^ (j + 2)
    rw [pow_succ']
  rw [he]
  exact (member_mul Nat.prime_two (by omega) ht2.le).mpr hgt

private theorem terms_infinite : (Set.ofPred P).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 ^ (j + 3)) ?_ powers_two_mem
  intro i j he
  have hmono := pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)
  have he' := hmono.injective he
  omega

private def Gap (d k : ℕ) : Prop := P k ∧ P (k + d) ∧
  ∀ i : Fin d, 0 < i.val → ¬ P (k + i.val)

private def blocker : ℕ := 41640927904370300154508936603455936348626591748630593262827592445686864000

set_option maxRecDepth 12000 in
private theorem dvd_blocker (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 172) : d ∣ blocker := by
  interval_cases d <;> decide

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 172 then decide n.Prime else decide (n < 173 ^ 2 ∧ n.gcd blocker = 1)

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hsmall
    obtain ⟨hb, hg⟩ : n < 173 ^ 2 ∧ n.gcd blocker = 1 := of_decide_eq_true h
    by_contra hp
    have hf := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hlo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hhi : n.minFac ≤ 172 := by
      by_contra! he
      have hs := Nat.pow_le_pow_left (show 173 ≤ n.minFac by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_blocker n.minFac (by omega) hhi)
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega

private def biggest (xs : List ℕ) : ℕ := xs.foldr max 0

private def checkFactors (n : ℕ) (xs : List ℕ) : Bool :=
  if n = 0 then decide (xs = []) else decide (xs.prod = n) && xs.all primeTest

private theorem biggest_eq_sup (xs : List ℕ) : biggest xs = xs.toFinset.sup id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold biggest at ih ⊢
      rw [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih, id_eq]

private theorem factor_sound {n : ℕ} {xs : List ℕ} (h : checkFactors n xs = true) : g n = biggest xs := by
  unfold checkFactors at h
  split at h
  · rename_i hn
    have hx : xs = [] := of_decide_eq_true h
    subst n
    subst xs
    simp [g, biggest]
  · obtain ⟨hprod, hprimes⟩ := Bool.and_eq_true_iff.mp h
    have hp := Nat.primeFactorsList_unique (of_decide_eq_true hprod : xs.prod = n)
      (fun _ hm => primeTest_sound (List.all_eq_true.mp hprimes _ hm))
    have hs : n.primeFactors = xs.toFinset := by
      ext p
      simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, List.mem_toFinset]
      exact hp.symm.mem_iff
    rw [g, hs, biggest_eq_sup]

private def checkPoint (n : ℕ) (row : List ℕ × List ℕ) (expected : Bool) : Bool :=
  checkFactors n row.1 && checkFactors (n - biggest row.1) row.2 &&
    decide (decide (biggest row.1 < biggest row.2) = expected)

private theorem point_sound {n : ℕ} {row : List ℕ × List ℕ} {expected : Bool}
    (h : checkPoint n row expected = true) : P n ↔ expected = true := by
  simp only [checkPoint, Bool.and_eq_true_iff] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have hb : decide (biggest row.1 < biggest row.2) = expected := of_decide_eq_true h₃
  unfold P
  rw [factor_sound h₁, factor_sound h₂, ← hb, decide_eq_true_eq]

private def checkGap (d k : ℕ) (rows : Array (List ℕ × List ℕ)) : Bool :=
  (List.range (d + 1)).all fun i => checkPoint (k + i) rows[i]! (decide (i = 0 ∨ i = d))

private theorem gap_sound {d k : ℕ} {rows : Array (List ℕ × List ℕ)}
    (h : checkGap d k rows = true) : Gap d k := by
  have hpoint (i : ℕ) (hi : i ≤ d) : P (k + i) ↔ i = 0 ∨ i = d := by
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    simpa only [decide_eq_true_eq] using point_sound hc
  refine ⟨by simpa only [Nat.add_zero] using (hpoint 0 (by omega)).mpr (Or.inl rfl),
    (hpoint d le_rfl).mpr (Or.inr rfl), ?_⟩
  intro i hi hp
  have he := (hpoint i.val i.isLt.le).mp hp
  have hlt := i.isLt
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_1 : Gap 1 224 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2, 7], [7, 31]), ([3, 3, 5, 5], [2, 2, 5, 11])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_2 : Gap 2 16 := gap_sound (rows := #[
    ([2, 2, 2, 2], [2, 7]), ([17], []), ([2, 3, 3], [3, 5])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_3 : Gap 3 72 := gap_sound (rows := #[
    ([2, 2, 2, 3, 3], [3, 23]), ([73], []), ([2, 37], [37]), ([3, 5, 5], [2, 5, 7])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_4 : Gap 4 32 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2], [2, 3, 5]), ([3, 11], [2, 11]), ([2, 17], [17]), ([5, 7], [2, 2, 7]),
    ([2, 2, 3, 3], [3, 11])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_5 : Gap 5 135 := gap_sound (rows := #[
    ([3, 3, 3, 5], [2, 5, 13]), ([2, 2, 2, 17], [7, 17]), ([137], []), ([2, 3, 23], [5, 23]),
    ([139], []), ([2, 2, 5, 7], [7, 19])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_6 : Gap 6 18 := gap_sound (rows := #[
    ([2, 3, 3], [3, 5]), ([19], []), ([2, 2, 5], [3, 5]), ([3, 7], [2, 7]),
    ([2, 11], [11]), ([23], []), ([2, 2, 2, 3], [3, 7])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_7 : Gap 7 128 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2, 2, 2], [2, 3, 3, 7]), ([3, 43], [2, 43]), ([2, 5, 13], [3, 3, 13]), ([131], []),
    ([2, 2, 3, 11], [11, 11]), ([7, 19], [2, 3, 19]), ([2, 67], [67]), ([3, 3, 3, 5], [2, 5, 13])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_8 : Gap 8 8 := gap_sound (rows := #[
    ([2, 2, 2], [2, 3]), ([3, 3], [2, 3]), ([2, 5], [5]), ([11], []),
    ([2, 2, 3], [3, 3]), ([13], []), ([2, 7], [7]), ([3, 5], [2, 5]),
    ([2, 2, 2, 2], [2, 7])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_9 : Gap 9 180 := gap_sound (rows := #[
    ([2, 2, 3, 3, 5], [5, 5, 7]), ([181], []), ([2, 7, 13], [13, 13]), ([3, 61], [2, 61]),
    ([2, 2, 2, 23], [7, 23]), ([5, 37], [2, 2, 37]), ([2, 3, 31], [5, 31]), ([11, 17], [2, 5, 17]),
    ([2, 2, 47], [3, 47]), ([3, 3, 3, 7], [2, 7, 13])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_10 : Gap 10 200 := gap_sound (rows := #[
    ([2, 2, 2, 5, 5], [3, 5, 13]), ([3, 67], [2, 67]), ([2, 101], [101]), ([7, 29], [2, 3, 29]),
    ([2, 2, 3, 17], [11, 17]), ([5, 41], [2, 2, 41]), ([2, 103], [103]), ([3, 3, 23], [2, 2, 2, 23]),
    ([2, 2, 2, 2, 13], [3, 5, 13]), ([11, 19], [2, 5, 19]), ([2, 3, 5, 7], [7, 29])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_11 : Gap 11 825 := gap_sound (rows := #[
    ([3, 5, 5, 11], [2, 11, 37]), ([2, 7, 59], [13, 59]), ([827], []), ([2, 2, 3, 3, 23], [5, 7, 23]),
    ([829], []), ([2, 5, 83], [3, 3, 83]), ([3, 277], [2, 277]), ([2, 2, 2, 2, 2, 2, 13], [3, 3, 7, 13]),
    ([7, 7, 17], [2, 2, 2, 2, 3, 17]), ([2, 3, 139], [5, 139]), ([5, 167], [2, 2, 167]), ([2, 2, 11, 19], [19, 43])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_12 : Gap 12 108 := gap_sound (rows := #[
    ([2, 2, 3, 3, 3], [3, 5, 7]), ([109], []), ([2, 5, 11], [3, 3, 11]), ([3, 37], [2, 37]),
    ([2, 2, 2, 2, 7], [3, 5, 7]), ([113], []), ([2, 3, 19], [5, 19]), ([5, 23], [2, 2, 23]),
    ([2, 2, 29], [3, 29]), ([3, 3, 13], [2, 2, 2, 13]), ([2, 59], [59]), ([7, 17], [2, 3, 17]),
    ([2, 2, 2, 3, 5], [5, 23])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_13 : Gap 13 512 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 3, 5, 17]), ([3, 3, 3, 19], [2, 13, 19]), ([2, 257], [257]), ([5, 103], [2, 2, 103]),
    ([2, 2, 3, 43], [11, 43]), ([11, 47], [2, 5, 47]), ([2, 7, 37], [13, 37]), ([3, 173], [2, 173]),
    ([2, 2, 2, 5, 13], [3, 13, 13]), ([521], []), ([2, 3, 3, 29], [17, 29]), ([523], []),
    ([2, 2, 131], [3, 131]), ([3, 5, 5, 7], [2, 7, 37])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_14 : Gap 14 546 := gap_sound (rows := #[
    ([2, 3, 7, 13], [13, 41]), ([547], []), ([2, 2, 137], [3, 137]), ([3, 3, 61], [2, 2, 2, 61]),
    ([2, 5, 5, 11], [7, 7, 11]), ([19, 29], [2, 3, 3, 29]), ([2, 2, 2, 3, 23], [23, 23]), ([7, 79], [2, 3, 79]),
    ([2, 277], [277]), ([3, 5, 37], [2, 7, 37]), ([2, 2, 139], [3, 139]), ([557], []),
    ([2, 3, 3, 31], [17, 31]), ([13, 43], [2, 2, 3, 43]), ([2, 2, 2, 2, 5, 7], [7, 79])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_15 : Gap 15 360 := gap_sound (rows := #[
    ([2, 2, 2, 3, 3, 5], [5, 71]), ([19, 19], [2, 3, 3, 19]), ([2, 181], [181]), ([3, 11, 11], [2, 2, 2, 2, 2, 11]),
    ([2, 2, 7, 13], [3, 3, 3, 13]), ([5, 73], [2, 2, 73]), ([2, 3, 61], [5, 61]), ([367], []),
    ([2, 2, 2, 2, 23], [3, 5, 23]), ([3, 3, 41], [2, 2, 2, 41]), ([2, 5, 37], [3, 3, 37]), ([7, 53], [2, 3, 53]),
    ([2, 2, 3, 31], [11, 31]), ([373], []), ([2, 11, 17], [3, 7, 17]), ([3, 5, 5, 5], [2, 5, 37])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_16 : Gap 16 608 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2, 19], [19, 31]), ([3, 7, 29], [2, 2, 5, 29]), ([2, 5, 61], [3, 3, 61]), ([13, 47], [2, 2, 3, 47]),
    ([2, 2, 3, 3, 17], [5, 7, 17]), ([613], []), ([2, 307], [307]), ([3, 5, 41], [2, 7, 41]),
    ([2, 2, 2, 7, 11], [5, 11, 11]), ([617], []), ([2, 3, 103], [5, 103]), ([619], []),
    ([2, 2, 5, 31], [19, 31]), ([3, 3, 3, 23], [2, 13, 23]), ([2, 311], [311]), ([7, 89], [2, 3, 89]),
    ([2, 2, 2, 2, 3, 13], [13, 47])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_17 : Gap 17 847 := gap_sound (rows := #[
    ([7, 11, 11], [2, 2, 11, 19]), ([2, 2, 2, 2, 53], [3, 5, 53]), ([3, 283], [2, 283]), ([2, 5, 5, 17], [7, 7, 17]),
    ([23, 37], [2, 11, 37]), ([2, 2, 3, 71], [11, 71]), ([853], []), ([2, 7, 61], [13, 61]),
    ([3, 3, 5, 19], [2, 2, 11, 19]), ([2, 2, 2, 107], [7, 107]), ([857], []), ([2, 3, 11, 13], [5, 13, 13]),
    ([859], []), ([2, 2, 5, 43], [19, 43]), ([3, 7, 41], [2, 2, 5, 41]), ([2, 431], [431]),
    ([863], []), ([2, 2, 2, 2, 2, 3, 3, 3], [3, 7, 41])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_18 : Gap 18 462 := gap_sound (rows := #[
    ([2, 3, 7, 11], [11, 41]), ([463], []), ([2, 2, 2, 2, 29], [3, 5, 29]), ([3, 5, 31], [2, 7, 31]),
    ([2, 233], [233]), ([467], []), ([2, 2, 3, 3, 13], [5, 7, 13]), ([7, 67], [2, 3, 67]),
    ([2, 5, 47], [3, 3, 47]), ([3, 157], [2, 157]), ([2, 2, 2, 59], [7, 59]), ([11, 43], [2, 5, 43]),
    ([2, 3, 79], [5, 79]), ([5, 5, 19], [2, 2, 2, 3, 19]), ([2, 2, 7, 17], [3, 3, 3, 17]), ([3, 3, 53], [2, 2, 2, 53]),
    ([2, 239], [239]), ([479], []), ([2, 2, 2, 2, 2, 3, 5], [5, 5, 19])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_19 : Gap 19 2275 := gap_sound (rows := #[
    ([5, 5, 7, 13], [2, 3, 13, 29]), ([2, 2, 569], [3, 569]), ([3, 3, 11, 23], [2, 7, 7, 23]), ([2, 17, 67], [3, 11, 67]),
    ([43, 53], [2, 3, 7, 53]), ([2, 2, 2, 3, 5, 19], [7, 17, 19]), ([2281], []), ([2, 7, 163], [13, 163]),
    ([3, 761], [2, 761]), ([2, 2, 571], [3, 571]), ([5, 457], [2, 2, 457]), ([2, 3, 3, 127], [17, 127]),
    ([2287], []), ([2, 2, 2, 2, 11, 13], [5, 5, 7, 13]), ([3, 7, 109], [2, 2, 5, 109]), ([2, 5, 229], [3, 3, 229]),
    ([29, 79], [2, 2, 7, 79]), ([2, 2, 3, 191], [11, 191]), ([2293], []), ([2, 31, 37], [37, 61])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_20 : Gap 20 2028 := gap_sound (rows := #[
    ([2, 2, 3, 13, 13], [5, 13, 31]), ([2029], []), ([2, 5, 7, 29], [3, 23, 29]), ([3, 677], [2, 677]),
    ([2, 2, 2, 2, 127], [3, 5, 127]), ([19, 107], [2, 3, 3, 107]), ([2, 3, 3, 113], [17, 113]), ([5, 11, 37], [2, 3, 3, 3, 37]),
    ([2, 2, 509], [3, 509]), ([3, 7, 97], [2, 2, 5, 97]), ([2, 1019], [1019]), ([2039], []),
    ([2, 2, 2, 3, 5, 17], [7, 17, 17]), ([13, 157], [2, 2, 3, 157]), ([2, 1021], [1021]), ([3, 3, 227], [2, 2, 2, 227]),
    ([2, 2, 7, 73], [3, 3, 3, 73]), ([5, 409], [2, 2, 409]), ([2, 3, 11, 31], [5, 13, 31]), ([23, 89], [2, 11, 89]),
    ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 3, 11, 31])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_21 : Gap 21 3927 := gap_sound (rows := #[
    ([3, 7, 11, 17], [2, 5, 17, 23]), ([2, 2, 2, 491], [7, 491]), ([3929], []), ([2, 3, 5, 131], [29, 131]),
    ([3931], []), ([2, 2, 983], [3, 983]), ([3, 3, 19, 23], [2, 5, 17, 23]), ([2, 7, 281], [13, 281]),
    ([5, 787], [2, 2, 787]), ([2, 2, 2, 2, 2, 3, 41], [5, 19, 41]), ([31, 127], [2, 3, 5, 127]), ([2, 11, 179], [3, 7, 179]),
    ([3, 13, 101], [2, 19, 101]), ([2, 2, 5, 197], [19, 197]), ([7, 563], [2, 3, 563]), ([2, 3, 3, 3, 73], [53, 73]),
    ([3943], []), ([2, 2, 2, 17, 29], [3, 3, 3, 5, 29]), ([3, 5, 263], [2, 7, 263]), ([2, 1973], [1973]),
    ([3947], []), ([2, 2, 3, 7, 47], [47, 83])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_22 : Gap 22 2666 := gap_sound (rows := #[
    ([2, 31, 43], [43, 61]), ([3, 7, 127], [2, 2, 5, 127]), ([2, 2, 23, 29], [7, 13, 29]), ([17, 157], [2, 2, 2, 2, 157]),
    ([2, 3, 5, 89], [29, 89]), ([2671], []), ([2, 2, 2, 2, 167], [3, 5, 167]), ([3, 3, 3, 3, 3, 11], [2, 11, 11, 11]),
    ([2, 7, 191], [13, 191]), ([5, 5, 107], [2, 2, 2, 3, 107]), ([2, 2, 3, 223], [11, 223]), ([2677], []),
    ([2, 13, 103], [5, 5, 103]), ([3, 19, 47], [2, 2, 2, 7, 47]), ([2, 2, 2, 5, 67], [3, 13, 67]), ([7, 383], [2, 3, 383]),
    ([2, 3, 3, 149], [17, 149]), ([2683], []), ([2, 2, 11, 61], [43, 61]), ([3, 5, 179], [2, 7, 179]),
    ([2, 17, 79], [3, 11, 79]), ([2687], []), ([2, 2, 2, 2, 2, 2, 2, 3, 7], [7, 383])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_23 : Gap 23 9025 := gap_sound (rows := #[
    ([5, 5, 19, 19], [2, 3, 19, 79]), ([2, 4513], [4513]), ([3, 3, 17, 59], [2, 2, 2, 19, 59]), ([2, 2, 37, 61], [3, 7, 7, 61]),
    ([9029], []), ([2, 3, 5, 7, 43], [11, 19, 43]), ([11, 821], [2, 5, 821]), ([2, 2, 2, 1129], [7, 1129]),
    ([3, 3011], [2, 3011]), ([2, 4517], [4517]), ([5, 13, 139], [2, 2, 2, 2, 2, 2, 139]), ([2, 2, 3, 3, 251], [5, 7, 251]),
    ([7, 1291], [2, 3, 1291]), ([2, 4519], [4519]), ([3, 23, 131], [2, 2, 17, 131]), ([2, 2, 2, 2, 5, 113], [79, 113]),
    ([9041], []), ([2, 3, 11, 137], [5, 13, 137]), ([9043], []), ([2, 2, 7, 17, 19], [5, 5, 19, 19]),
    ([3, 3, 3, 5, 67], [2, 67, 67]), ([2, 4523], [4523]), ([83, 109], [2, 41, 109]), ([2, 2, 2, 3, 13, 29], [29, 311])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_24 : Gap 24 4968 := gap_sound (rows := #[
    ([2, 2, 2, 3, 3, 3, 23], [5, 23, 43]), ([4969], []), ([2, 5, 7, 71], [3, 23, 71]), ([3, 1657], [2, 1657]),
    ([2, 2, 11, 113], [43, 113]), ([4973], []), ([2, 3, 829], [5, 829]), ([5, 5, 199], [2, 2, 2, 3, 199]),
    ([2, 2, 2, 2, 311], [3, 5, 311]), ([3, 3, 7, 79], [2, 31, 79]), ([2, 19, 131], [37, 131]), ([13, 383], [2, 2, 3, 383]),
    ([2, 2, 3, 5, 83], [59, 83]), ([17, 293], [2, 2, 2, 2, 293]), ([2, 47, 53], [3, 31, 53]), ([3, 11, 151], [2, 2, 2, 2, 2, 151]),
    ([2, 2, 2, 7, 89], [5, 11, 89]), ([5, 997], [2, 2, 997]), ([2, 3, 3, 277], [17, 277]), ([4987], []),
    ([2, 2, 29, 43], [5, 23, 43]), ([3, 1663], [2, 1663]), ([2, 5, 499], [3, 3, 499]), ([7, 23, 31], [2, 2, 2, 2, 2, 5, 31]),
    ([2, 2, 2, 2, 2, 2, 2, 3, 13], [13, 383])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_25 : Gap 25 8750 := gap_sound (rows := #[
    ([2, 5, 5, 5, 5, 7], [7, 1249]), ([3, 2917], [2, 2917]), ([2, 2, 2, 2, 547], [3, 5, 547]), ([8753], []),
    ([2, 3, 1459], [5, 1459]), ([5, 17, 103], [2, 2, 3, 7, 103]), ([2, 2, 11, 199], [43, 199]), ([3, 3, 7, 139], [2, 31, 139]),
    ([2, 29, 151], [3, 19, 151]), ([19, 461], [2, 3, 3, 461]), ([2, 2, 2, 3, 5, 73], [7, 17, 73]), ([8761], []),
    ([2, 13, 337], [5, 5, 337]), ([3, 23, 127], [2, 2, 17, 127]), ([2, 2, 7, 313], [3, 3, 3, 313]), ([5, 1753], [2, 2, 1753]),
    ([2, 3, 3, 487], [17, 487]), ([11, 797], [2, 5, 797]), ([2, 2, 2, 2, 2, 2, 137], [3, 3, 7, 137]), ([3, 37, 79], [2, 5, 11, 79]),
    ([2, 5, 877], [3, 3, 877]), ([7, 7, 179], [2, 2, 2, 2, 3, 179]), ([2, 2, 3, 17, 43], [7, 29, 43]), ([31, 283], [2, 3, 5, 283]),
    ([2, 41, 107], [3, 3, 3, 3, 107]), ([3, 3, 3, 5, 5, 13], [2, 13, 337])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_26 : Gap 26 6174 := gap_sound (rows := #[
    ([2, 3, 3, 7, 7, 7], [7, 881]), ([5, 5, 13, 19], [2, 2, 3, 3, 3, 3, 19]), ([2, 2, 2, 2, 2, 193], [31, 193]), ([3, 29, 71], [2, 43, 71]),
    ([2, 3089], [3089]), ([37, 167], [2, 2, 3, 3, 167]), ([2, 2, 3, 5, 103], [59, 103]), ([7, 883], [2, 3, 883]),
    ([2, 11, 281], [3, 7, 281]), ([3, 3, 3, 229], [2, 13, 229]), ([2, 2, 2, 773], [7, 773]), ([5, 1237], [2, 2, 1237]),
    ([2, 3, 1031], [5, 1031]), ([23, 269], [2, 11, 269]), ([2, 2, 7, 13, 17], [3, 11, 11, 17]), ([3, 2063], [2, 2063]),
    ([2, 5, 619], [3, 3, 619]), ([41, 151], [2, 2, 2, 5, 151]), ([2, 2, 2, 2, 3, 3, 43], [11, 13, 43]), ([11, 563], [2, 5, 563]),
    ([2, 19, 163], [37, 163]), ([3, 5, 7, 59], [2, 2, 2, 13, 59]), ([2, 2, 1549], [3, 1549]), ([6197], []),
    ([2, 3, 1033], [5, 1033]), ([6199], []), ([2, 2, 2, 5, 5, 31], [31, 199])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_27 : Gap 27 20033 := gap_sound (rows := #[
    ([13, 23, 67], [2, 67, 149]), ([2, 3, 3, 3, 7, 53], [13, 29, 53]), ([5, 4007], [2, 2, 4007]), ([2, 2, 5009], [3, 5009]),
    ([3, 6679], [2, 6679]), ([2, 43, 233], [5, 17, 233]), ([29, 691], [2, 2, 7, 691]), ([2, 2, 2, 3, 5, 167], [7, 17, 167]),
    ([7, 7, 409], [2, 2, 2, 2, 3, 409]), ([2, 11, 911], [3, 7, 911]), ([3, 3, 17, 131], [2, 2, 2, 19, 131]), ([2, 2, 5011], [3, 5011]),
    ([5, 19, 211], [2, 47, 211]), ([2, 3, 13, 257], [7, 11, 257]), ([20047], []), ([2, 2, 2, 2, 7, 179], [3, 37, 179]),
    ([3, 41, 163], [2, 61, 163]), ([2, 5, 5, 401], [7, 7, 401]), ([20051], []), ([2, 2, 3, 3, 557], [5, 7, 557]),
    ([11, 1823], [2, 5, 1823]), ([2, 37, 271], [73, 271]), ([3, 5, 7, 191], [2, 2, 2, 13, 191]), ([2, 2, 2, 23, 109], [3, 61, 109]),
    ([31, 647], [2, 3, 5, 647]), ([2, 3, 3343], [5, 3343]), ([13, 1543], [2, 2, 3, 1543]), ([2, 2, 5, 17, 59], [3, 59, 113])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_28 : Gap 28 4560 := gap_sound (rows := #[
    ([2, 2, 2, 2, 3, 5, 19], [19, 239]), ([4561], []), ([2, 2281], [2281]), ([3, 3, 3, 13, 13], [2, 5, 5, 7, 13]),
    ([2, 2, 7, 163], [3, 3, 3, 163]), ([5, 11, 83], [2, 3, 3, 3, 83]), ([2, 3, 761], [5, 761]), ([4567], []),
    ([2, 2, 2, 571], [7, 571]), ([3, 1523], [2, 1523]), ([2, 5, 457], [3, 3, 457]), ([7, 653], [2, 3, 653]),
    ([2, 2, 3, 3, 127], [5, 7, 127]), ([17, 269], [2, 2, 2, 2, 269]), ([2, 2287], [2287]), ([3, 5, 5, 61], [2, 37, 61]),
    ([2, 2, 2, 2, 2, 11, 13], [3, 3, 3, 13, 13]), ([23, 199], [2, 11, 199]), ([2, 3, 7, 109], [41, 109]), ([19, 241], [2, 3, 3, 241]),
    ([2, 2, 5, 229], [19, 229]), ([3, 3, 509], [2, 2, 2, 509]), ([2, 29, 79], [3, 19, 79]), ([4583], []),
    ([2, 2, 2, 3, 191], [23, 191]), ([5, 7, 131], [2, 17, 131]), ([2, 2293], [2293]), ([3, 11, 139], [2, 2, 2, 2, 2, 139]),
    ([2, 2, 31, 37], [3, 37, 41])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_29 : Gap 29 29602 := gap_sound (rows := #[
    ([2, 19, 19, 41], [7, 41, 103]), ([7, 4229], [2, 3, 4229]), ([2, 2, 3, 2467], [11, 2467]), ([5, 31, 191], [2, 7, 11, 191]),
    ([2, 113, 131], [3, 3, 5, 5, 131]), ([3, 71, 139], [2, 2, 53, 139]), ([2, 2, 2, 3701], [7, 3701]), ([29, 1021], [2, 2, 7, 1021]),
    ([2, 3, 3, 5, 7, 47], [17, 37, 47]), ([29611], []), ([2, 2, 11, 673], [43, 673]), ([3, 9871], [2, 9871]),
    ([2, 13, 17, 67], [3, 3, 7, 7, 67]), ([5, 5923], [2, 2, 5923]), ([2, 2, 2, 2, 3, 617], [47, 617]), ([7, 4231], [2, 3, 4231]),
    ([2, 59, 251], [3, 3, 13, 251]), ([3, 3, 3, 1097], [2, 13, 1097]), ([2, 2, 5, 1481], [19, 1481]), ([19, 1559], [2, 3, 3, 1559]),
    ([2, 3, 4937], [5, 4937]), ([11, 2693], [2, 5, 2693]), ([2, 2, 2, 7, 23, 23], [3, 3, 11, 13, 23]), ([3, 5, 5, 5, 79], [2, 11, 17, 79]),
    ([2, 14813], [14813]), ([13, 43, 53], [2, 3, 3, 31, 53]), ([2, 2, 3, 3, 823], [5, 7, 823]), ([29629], []),
    ([2, 5, 2963], [3, 3, 2963]), ([3, 7, 17, 83], [2, 2, 83, 89])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_30 : Gap 30 9945 := gap_sound (rows := #[
    ([3, 3, 5, 13, 17], [2, 2, 2, 17, 73]), ([2, 4973], [4973]), ([7, 7, 7, 29], [2, 3, 3, 19, 29]), ([2, 2, 3, 829], [11, 829]),
    ([9949], []), ([2, 5, 5, 199], [7, 7, 199]), ([3, 31, 107], [2, 2, 23, 107]), ([2, 2, 2, 2, 2, 311], [31, 311]),
    ([37, 269], [2, 2, 3, 3, 269]), ([2, 3, 3, 7, 79], [5, 5, 5, 79]), ([5, 11, 181], [2, 3, 3, 3, 181]), ([2, 2, 19, 131], [3, 5, 5, 131]),
    ([3, 3319], [2, 3319]), ([2, 13, 383], [5, 5, 383]), ([23, 433], [2, 11, 433]), ([2, 2, 2, 3, 5, 83], [7, 17, 83]),
    ([7, 1423], [2, 3, 1423]), ([2, 17, 293], [3, 11, 293]), ([3, 3, 3, 3, 3, 41], [2, 11, 11, 41]), ([2, 2, 47, 53], [11, 17, 53]),
    ([5, 1993], [2, 2, 1993]), ([2, 3, 11, 151], [5, 13, 151]), ([9967], []), ([2, 2, 2, 2, 7, 89], [3, 37, 89]),
    ([3, 3323], [2, 3323]), ([2, 5, 997], [3, 3, 997]), ([13, 13, 59], [2, 2, 2, 3, 7, 59]), ([2, 2, 3, 3, 277], [5, 7, 277]),
    ([9973], []), ([2, 4987], [4987]), ([3, 5, 5, 7, 19], [2, 2, 19, 131])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_31 : Gap 31 21025 := gap_sound (rows := #[
    ([5, 5, 29, 29], [2, 2, 29, 181]), ([2, 10513], [10513]), ([3, 43, 163], [2, 2, 2, 2, 2, 2, 2, 163]), ([2, 2, 7, 751], [3, 3, 3, 751]),
    ([17, 1237], [2, 2, 2, 2, 1237]), ([2, 3, 5, 701], [29, 701]), ([21031], []), ([2, 2, 2, 11, 239], [3, 29, 239]),
    ([3, 3, 3, 19, 41], [2, 2, 2, 2, 2, 2, 2, 2, 2, 41]), ([2, 13, 809], [5, 5, 809]), ([5, 7, 601], [2, 17, 601]), ([2, 2, 3, 1753], [11, 1753]),
    ([109, 193], [2, 2, 3, 3, 3, 193]), ([2, 67, 157], [7, 19, 157]), ([3, 7013], [2, 7013]), ([2, 2, 2, 2, 5, 263], [79, 263]),
    ([53, 397], [2, 2, 13, 397]), ([2, 3, 3, 7, 167], [5, 5, 5, 167]), ([11, 1913], [2, 5, 1913]), ([2, 2, 5261], [3, 5261]),
    ([3, 5, 23, 61], [2, 2, 2, 43, 61]), ([2, 17, 619], [3, 11, 619]), ([13, 1619], [2, 2, 3, 1619]), ([2, 2, 2, 3, 877], [23, 877]),
    ([7, 31, 97], [2, 2, 2, 3, 3, 3, 97]), ([2, 5, 5, 421], [7, 7, 421]), ([3, 3, 2339], [2, 2, 2, 2339]), ([2, 2, 19, 277], [3, 5, 5, 277]),
    ([37, 569], [2, 2, 3, 3, 569]), ([2, 3, 11, 11, 29], [5, 5, 29, 29]), ([5, 4211], [2, 2, 4211]), ([2, 2, 2, 2, 2, 2, 7, 47], [3, 47, 149])]) (by decide)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem gap_32 : Gap 32 16384 := gap_sound (rows := #[
    ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 8191]), ([5, 29, 113], [2, 2, 2, 2, 3, 3, 113]), ([2, 3, 2731], [5, 2731]), ([7, 2341], [2, 3, 2341]),
    ([2, 2, 17, 241], [67, 241]), ([3, 3, 3, 607], [2, 13, 607]), ([2, 5, 11, 149], [109, 149]), ([37, 443], [2, 2, 3, 3, 443]),
    ([2, 2, 2, 3, 683], [23, 683]), ([13, 13, 97], [2, 2, 2, 3, 7, 97]), ([2, 7, 1171], [13, 1171]), ([3, 5, 1093], [2, 7, 1093]),
    ([2, 2, 4099], [3, 4099]), ([19, 863], [2, 3, 3, 863]), ([2, 3, 3, 911], [17, 911]), ([23, 23, 31], [2, 2, 2, 2, 3, 11, 31]),
    ([2, 2, 2, 2, 5, 5, 41], [3, 7, 19, 41]), ([3, 7, 11, 71], [2, 5, 23, 71]), ([2, 59, 139], [3, 3, 13, 139]), ([47, 349], [2, 23, 349]),
    ([2, 2, 3, 1367], [11, 1367]), ([5, 17, 193], [2, 2, 3, 7, 193]), ([2, 13, 631], [5, 5, 631]), ([3, 3, 1823], [2, 2, 2, 1823]),
    ([2, 2, 2, 7, 293], [5, 11, 293]), ([61, 269], [2, 2, 3, 5, 269]), ([2, 3, 5, 547], [29, 547]), ([16411], []),
    ([2, 2, 11, 373], [43, 373]), ([3, 5471], [2, 5471]), ([2, 29, 283], [3, 19, 283]), ([5, 7, 7, 67], [2, 2, 61, 67]),
    ([2, 2, 2, 2, 2, 3, 3, 3, 19], [19, 863])]) (by decide)

/-- Each positive gap up to 32 occurs between consecutive terms. -/
theorem small_gap (d : ℕ) (h₁ : 1 ≤ d) (h₂ : d ≤ 32) : ∃ k, Gap d k := by
  interval_cases d
  · exact ⟨224, gap_1⟩
  · exact ⟨16, gap_2⟩
  · exact ⟨72, gap_3⟩
  · exact ⟨32, gap_4⟩
  · exact ⟨135, gap_5⟩
  · exact ⟨18, gap_6⟩
  · exact ⟨128, gap_7⟩
  · exact ⟨8, gap_8⟩
  · exact ⟨180, gap_9⟩
  · exact ⟨200, gap_10⟩
  · exact ⟨825, gap_11⟩
  · exact ⟨108, gap_12⟩
  · exact ⟨512, gap_13⟩
  · exact ⟨546, gap_14⟩
  · exact ⟨360, gap_15⟩
  · exact ⟨608, gap_16⟩
  · exact ⟨847, gap_17⟩
  · exact ⟨462, gap_18⟩
  · exact ⟨2275, gap_19⟩
  · exact ⟨2028, gap_20⟩
  · exact ⟨3927, gap_21⟩
  · exact ⟨2666, gap_22⟩
  · exact ⟨9025, gap_23⟩
  · exact ⟨4968, gap_24⟩
  · exact ⟨8750, gap_25⟩
  · exact ⟨6174, gap_26⟩
  · exact ⟨20033, gap_27⟩
  · exact ⟨4560, gap_28⟩
  · exact ⟨29602, gap_29⟩
  · exact ⟨9945, gap_30⟩
  · exact ⟨21025, gap_31⟩
  · exact ⟨16384, gap_32⟩

private theorem nth_gap_of_gap {d k : ℕ} (hd : 0 < d) (hk : Gap d k) :
    ∃ j : ℕ, k = Nat.nth P j ∧ Nat.nth P (j + 1) = k + d := by
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq hk.1
  obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq hk.2.1
  have hji : j < i := (Nat.nth_lt_nth terms_infinite).mp (by rw [hj, hi]; omega)
  have hnext : i = j + 1 := by
    by_contra! hne
    have hjn : k < Nat.nth P (j + 1) := by
      rw [← hj]
      exact (Nat.nth_lt_nth terms_infinite).mpr (by omega)
    have hin : Nat.nth P (j + 1) < k + d := by
      rw [← hi]
      exact (Nat.nth_lt_nth terms_infinite).mpr (by omega)
    let r := Nat.nth P (j + 1) - k
    have hr : r < d := by dsimp [r]; omega
    have hpos : 0 < r := by dsimp [r]; omega
    have he : k + r = Nat.nth P (j + 1) := by dsimp [r]; omega
    exact hk.2.2 ⟨r, hr⟩ hpos (by rw [he]; exact Nat.nth_mem_of_infinite terms_infinite _)
  exact ⟨j, hj.symm, hnext ▸ hi⟩

private def EndpointGap (d k : ℕ) : Prop := FactorWitness k ∧ FactorWitness (k + d) ∧
  ∀ i : Fin d, 0 < i.val → ¬ FactorWitness (k + i.val)

/-- Unbounded endpoint witnesses with no intervening factor witnesses, for odd gaps. -/
def H1 : Prop := ∀ d : ℕ, Odd d → ∀ b : ℕ, ∃ k : ℕ, b < k ∧ EndpointGap d k

/-- Unbounded endpoint witnesses with no intervening factor witnesses, for positive even gaps. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → Even d → ∀ b : ℕ, ∃ k : ℕ, b < k ∧ EndpointGap d k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232724.main := by
  intro h₁ h₂ d hd
  have hEnd (b : ℕ) : ∃ k : ℕ, b < k ∧ EndpointGap d k := by
    rcases Nat.even_or_odd d with he | ho
    · exact h₂ d (by omega) he b
    · exact h₁ d ho b
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, hk, he⟩ := hEnd (Nat.nth P b)
  have hgap : Gap d k := ⟨(member_iff k).mpr he.1, (member_iff (k + d)).mpr he.2.1,
    fun i hi hp => he.2.2 i hi ((member_iff _).mp hp)⟩
  obtain ⟨j, hj, hnext⟩ := nth_gap_of_gap (by omega) hgap
  have hjb : b < j := (Nat.nth_lt_nth terms_infinite).mp (hj ▸ hk)
  refine ⟨j + 1, ?_, by omega⟩
  change 1 ≤ j + 1 ∧ a (j + 1 + 1) - a (j + 1) = d
  simp only [a, Nat.add_sub_cancel]
  rw [hnext, ← hj]
  exact ⟨by omega, Nat.add_sub_cancel_left _ _⟩

end OMA.R_oeis_a232724_R1
