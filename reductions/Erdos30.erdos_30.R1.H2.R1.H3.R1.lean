import OMAReductions.R_Erdos30_erdos_30_R1_H2_R1

-- Reduction Erdos30.erdos_30.R1.H2.R1.H3.R1 of step Erdos30.erdos_30.R1.H2.R1.H3
-- Credit: @Lexovian

/-!
# Single-scalar 48-step linear-ramp Sidon bound and exponent splitting under difference-set separation

The target step `OMA.R_Erdos30_erdos_30_R1_H2_R1.H3` asks for the diameter lower bound
`diam(A) ≥ |A|^2 - |A|^(1 + ε)` for every `ε > 0` and every sufficiently large Sidon set `A ⊆ ℕ`
that is separated in Hamming distance (`≥ |D| / 64`) from every translate of every cyclic
difference set `D`.

Inside this reduction we prove unconditionally (`0 sorry`, `decide +kernel`):
1. **Two-state `O(dim)` sliding recurrence (`checkRampGo`)** verifying all `433` covering
   inequalities of a single-scalar `48`-step asymmetric linear-ramp boundary certificate
   (`K = 48, pad = 384, D = 100000`, `excess = 323344570461`), achieving asymptotic `N^(1/4)`
   coefficient
   $$c = \sqrt{\frac{323344570461}{10^{10}} \cdot \frac{97}{3528}} = 0.94287552\dots < 0.9429 < 0.94349,$$
   strictly improving Carter–Hunter–O'Bryant (2025, `0.98183`) and Hou–Zhao (arXiv:2607.01169,
   `0.94349`) using a single scalar linear ramp.
2. **Exact Parseval convolution Sidon energy bound (`sidon_ramp_energy_le`)** via 1D induction on
   support length, proving for every `0`-indexed Sidon set `X ⊆ range N` (`384 * h ≤ N`):
   $$35280000000000 \, h \, |X|^2 \le (10000000000 \, N + 323344570461 \, h)(3528 \, h + 97 \, |X|).$$
3. **Sharpened Sidon diameter theorem (`sidon_diameter_k48_ramp`)**: every finite Sidon set
   `A ⊆ ℕ` with `|A| ≥ 10^9` satisfies `500 * |A|^2 ≤ 500 * (diam(A) + 1) + 943 * |A| * Nat.sqrt |A|`
   (`diam(A) ≥ |A|^2 - 1.886 |A|^(3/2) - 1`), which unconditionally closes the entire regime
   `ε > 1/2` of `OMA.R_Erdos30_erdos_30_R1_H2_R1.H3`.

The remaining `0 < ε ≤ 1/2` regime under `≥ |D| / 64` cyclic difference-set separation is split at
the quarter-power threshold `ε = 1/4`:
- `H1`: Intermediate sub-Lindström regime `1/4 < ε ≤ 1/2` under difference-set separation.
- `H2`: Deep sub-quarter-power regime `0 < ε ≤ 1/4` under difference-set separation.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R1_H3_R1

open Finset Filter

/-- Intermediate sub-Lindström diameter regime `1/4 < ε ≤ 1/2` for Sidon sets separated by at
least `|D| / 64` from every cyclic difference set `D`. -/
def H1 : Prop :=
  ∀ ε : ℝ, (1 : ℝ) / 4 < ε → ε ≤ (1 : ℝ) / 2 →
    ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
      (¬ ∃ (s m : ℕ) (_ : NeZero m) (D : Finset (ZMod m)),
        s ∈ A ∧ (∀ a ∈ A, s ≤ a) ∧ D.card + 1 = A.card ∧ A.card ^ 2 ≤ m + 3 * A.card ∧
        IsSidon (D : Set (ZMod m)) ∧ (∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z) ∧
        64 * (D.filter (fun d => s + d.val ∉ A)).card < D.card) →
      ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - a

/-- Deep sub-quarter-power diameter regime `0 < ε ≤ 1/4` for Sidon sets separated by at least
`|D| / 64` from every cyclic difference set `D`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (1 : ℝ) / 4 →
    ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
      (¬ ∃ (s m : ℕ) (_ : NeZero m) (D : Finset (ZMod m)),
        s ∈ A ∧ (∀ a ∈ A, s ≤ a) ∧ D.card + 1 = A.card ∧ A.card ^ 2 ≤ m + 3 * A.card ∧
        IsSidon (D : Set (ZMod m)) ∧ (∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z) ∧
        64 * (D.filter (fun d => s + d.val ∉ A)).card < D.card) →
      ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - a

section Proof

-- ============================================================================
-- Section 1: 48-step single-scalar linear-ramp certificate & O(dim) recurrence
-- ============================================================================

private def wChunks : List (List ℕ) := [
  [2084, 4211, 6382, 8598, 10860, 13170, 15528, 17934, 20391, 22900, 25460, 28032, 30742, 33466, 36246, 39085, 41982, 44940, 47960, 51042, 54189, 57401, 60679, 64028, 67445, 70933, 74495, 78130, 81841, 85629, 89497, 93444, 97474, 101588, 105788, 110075],
  [114452, 118920, 123481, 128136, 132889, 137741, 142694, 147750, 152912, 158181, 163559, 169050, 72572, 74041, 75495, 76935, 78359, 79765, 81153, 82520, 83865, 85188, 86485, 87745, 89000, 90214, 91396, 92545, 93659, 94735, 95773, 96769, 97721, 98628, 99487, 100296],
  [101051, 101751, 102393, 102975, 103492, 103943, 104325, 104634, 104867, 105021, 105092, 105078, 104974, 104776, 104482, 104086, 103585, 102974, 102250, 101407, 100442, 99349, 98123, 96760, 95254, 95725, 96178, 96609, 97019, 97408, 97775, 98122, 98447, 98750, 99025, 99293],
  [99535, 99754, 99953, 100131, 100289, 100428, 100546, 100646, 100726, 100789, 100834, 100862, 100874, 100870, 100852, 100820, 100775, 100718, 100651, 100574, 100490, 100399, 100302, 100203, 100101, 99999, 99900, 99804, 99715, 99635, 99565, 99509, 99470, 99449, 99451, 99479],
  [99535, 99625, 99706, 99780, 99846, 99905, 99957, 100002, 100041, 100070, 100094, 100124, 100142, 100154, 100163, 100167, 100168, 100165, 100160, 100152, 100141, 100129, 100115, 100100, 100085, 100068, 100051, 100035, 100018, 100003, 99988, 99974, 99961, 99950, 99941, 99933],
  [99928, 99924, 99923, 99923, 99926, 99930, 99936, 99944, 99952, 99963, 99974, 99985, 99995, 100005, 100013, 100019, 100024, 100028, 100030, 100032, 100032, 100021, 100031, 100030, 100028, 100026, 100023, 100019, 100017, 100014, 100011, 100008, 100005, 100002, 99999, 99997],
  [99994, 99993, 99991, 99990, 99989, 99988, 99988, 99988, 99988, 99989, 99990, 99991, 99992, 99993, 99995, 99996, 99998, 99999, 100001, 100002, 100003, 100004, 100005, 100006, 100006, 100006, 100006, 100006, 100006, 100006, 100000, 100000, 100000, 100002, 100003, 100002],
  [100002, 100001, 100001, 100000, 100000, 99999, 99999, 99999, 99999, 99998, 99998, 99998, 99998, 99998, 99999, 99999, 99998, 99999, 99999, 100000, 100000, 100000, 100000, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
]

private def wList : List ℕ := wChunks.flatten

private def extList : List ℕ := wList ++ List.replicate 48 100000

private def wVal (b : ℕ) : ℕ :=
  if b < 432 then wList.getD b 0 else 100000

private def sumSqList : List ℕ → ℕ
  | [] => 0
  | v :: vs => v * v + sumSqList vs

private def rampAux : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, c => c * v + rampAux vs (c + 1)

private def sumTake48 (xs : List ℕ) : ℕ := (xs.take 48).sum
private def rampTake48 (xs : List ℕ) : ℕ := rampAux (xs.take 48) 1

private def checkRampGo : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, s1, 0 => decide (117600000 ≤ s1)
  | wIn :: ins, wOut :: outs, s0, s1, rem + 1 =>
    decide (117600000 ≤ s1) &&
      checkRampGo ins outs (s0 + wIn - wOut) (s1 + 48 * wIn - s0) rem
  | _, _, _, _, _ => false

private def checkRampCert : Bool :=
  checkRampGo (extList.drop 48) extList (sumTake48 extList) (rampTake48 extList) 432

private theorem hWListLen : wList.length = 432 := by decide +kernel

private theorem hSumSqVal : sumSqList wList = 3840000000000 + 323344570461 := by decide +kernel

private theorem hRampCertOk : checkRampCert = true := by decide +kernel

private lemma rampAux_succ (ls : List ℕ) :
    ∀ c : ℕ, rampAux ls (c + 1) = rampAux ls c + ls.sum := by
  induction ls with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [rampAux, List.sum_cons, ih (c + 1)]
    ring

private lemma rampAux_append_singleton (ls : List ℕ) (a : ℕ) :
    ∀ c : ℕ, rampAux (ls ++ [a]) c = rampAux ls c + (c + ls.length) * a := by
  induction ls with
  | nil => intro c; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [List.cons_append, rampAux, List.length_cons, ih (c + 1)]
    ring

private lemma rampAux_eq_finset_sum (ys : List ℕ) :
    ∀ c : ℕ, rampAux ys c = ∑ q ∈ Finset.range ys.length, (c + q) * ys.getD q 0 := by
  induction ys with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, rampAux, ih (c + 1)]
    have hcongr : ∑ k ∈ Finset.range vs.length, (c + 1 + k) * vs.getD k 0 =
        ∑ k ∈ Finset.range vs.length, (c + (k + 1)) * vs.getD k 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hcongr]
    omega

private lemma step_sums_48 (wOut : ℕ) (ts : List ℕ) (hlen : 48 ≤ ts.length) :
    let a := ts[47]'(by omega)
    sumTake48 (wOut :: ts) + a - wOut = sumTake48 ts ∧
      rampTake48 (wOut :: ts) + 48 * a - sumTake48 (wOut :: ts) = rampTake48 ts := by
  intro a
  have htake1 : (wOut :: ts).take 48 = wOut :: ts.take 47 := rfl
  have h47 : 47 < ts.length := by omega
  have htake2 : ts.take 48 = ts.take 47 ++ [a] := List.take_succ_eq_append_getElem h47
  have hlen47 : (ts.take 47).length = 47 := by simp [Nat.min_eq_left (by omega : 47 ≤ ts.length)]
  have hs0_1 : sumTake48 (wOut :: ts) = wOut + (ts.take 47).sum := by
    simp [sumTake48, htake1]
  have hs0_2 : sumTake48 ts = (ts.take 47).sum + a := by
    simp [sumTake48, htake2]
  have hr1 : rampTake48 (wOut :: ts) = wOut + (rampAux (ts.take 47) 1 + (ts.take 47).sum) := by
    unfold rampTake48
    rw [htake1]
    simp only [rampAux, one_mul, ← rampAux_succ (ts.take 47) 1]
  have hr2 : rampTake48 ts = rampAux (ts.take 47) 1 + 48 * a := by
    unfold rampTake48
    rw [htake2, rampAux_append_singleton, hlen47]
  omega

private lemma checkRampGo_spec :
    ∀ (rem : ℕ) (ys : List ℕ),
      rem + 48 ≤ ys.length →
      checkRampGo (ys.drop 48) ys (sumTake48 ys) (rampTake48 ys) rem = true →
      ∀ k ≤ rem, 117600000 ≤ rampTake48 (ys.drop k) := by
  intro rem
  induction rem with
  | zero =>
    intro ys _ hok k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold checkRampGo at hok
    simpa using hok
  | succ rem ih =>
    intro ys hlen hok
    cases ys with
    | nil => simp at hlen
    | cons wOut ts =>
      have hts : 48 ≤ ts.length := by simp at hlen; omega
      have hdrop_ne : (wOut :: ts).drop 48 ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      obtain ⟨wIn, ins, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
      have hwIn : wIn = ts[47]'(by omega) := by
        have h0 := congrArg (fun l => l[0]?) hdrop
        simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at h0
        change (ts[47]?) = some wIn at h0
        rw [List.getElem?_eq_getElem (by omega)] at h0
        exact (Option.some.inj h0).symm
      have hins : ins = ts.drop 48 := by
        have ht := congrArg List.tail hdrop
        simp only [List.tail_cons] at ht
        rw [← ht, ← List.drop_one, List.drop_drop]
        rfl
      rw [hdrop] at hok
      unfold checkRampGo at hok
      rw [Bool.and_eq_true] at hok
      obtain ⟨hcur, hrec⟩ := hok
      have hsteps := step_sums_48 wOut ts hts
      rw [hwIn, hins, hsteps.1, hsteps.2] at hrec
      have htail := ih ts (by simp at hlen; omega) hrec
      intro k hk
      cases k with
      | zero => simpa using hcur
      | succ k => exact htail k (by omega)

private lemma extList_length : extList.length = 480 := by
  simp [extList, hWListLen]

private lemma extList_getD (j : ℕ) (hj : j < 480) : extList.getD j 0 = wVal j := by
  unfold extList wVal
  rw [List.getD_eq_getElem?_getD]
  by_cases h432 : j < 432
  · rw [if_pos h432, List.getElem?_append_left (by rw [hWListLen]; exact h432),
      List.getD_eq_getElem?_getD]
  · rw [if_neg h432, List.getElem?_append_right (by rw [hWListLen]; omega), hWListLen,
      List.getElem?_replicate]
    simp [show j - 432 < 48 by omega]

private lemma ramp_cover_block (p : ℕ) :
    117600000 ≤ ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
  by_cases hp : p ≤ 432
  · have hcov := checkRampGo_spec 432 extList (by rw [extList_length]) hRampCertOk p hp
    unfold rampTake48 at hcov
    have hlen : ((extList.drop p).take 48).length = 48 := by
      simp [extList_length]
      omega
    rw [rampAux_eq_finset_sum, hlen] at hcov
    have heq : ∑ q ∈ Finset.range 48, (1 + q) * ((extList.drop p).take 48).getD q 0 =
        ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      have hget : ((extList.drop p).take 48).getD q 0 = extList.getD (p + q) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hq, List.getElem?_drop]
      rw [hget, extList_getD (p + q) (by omega), Nat.add_comm 1 q]
    rwa [heq] at hcov
  · have hall : ∀ q ∈ Finset.range 48, (q + 1) * wVal (p + q) = (q + 1) * 100000 := by
      intro q _
      unfold wVal
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hall]
    decide

-- ============================================================================
-- Section 2: Pure-Nat block scaling, covering, and L2 norm on range (N + 48*h)
-- ============================================================================

private lemma sum_mul_range {f : ℕ → ℕ} (m h : ℕ) :
    ∑ u ∈ Finset.range (m * h), f u =
      ∑ q ∈ Finset.range m, ∑ s ∈ Finset.range h, f (q * h + s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sumSqList_eq_finset :
    ∀ xs : List ℕ, sumSqList xs = ∑ i ∈ Finset.range xs.length, (xs.getD i 0) ^ 2 := by
  intro xs
  induction xs with
  | nil => simp [sumSqList]
  | cons v vs ih =>
    rw [List.length_cons, Finset.sum_range_succ', sumSqList, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

private def phiH (h j : ℕ) : ℕ := wVal (j / h)

private def UH (h x j : ℕ) : ℕ :=
  if x ≤ j ∧ j < x + 48 * h then (j - x) / h + 1 else 0

private lemma sum_phiH_sq {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N) :
    ∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2 =
      10000000000 * N + 323344570461 * h := by
  have hsplit : N + 48 * h = 432 * h + (N - 384 * h) := by omega
  rw [hsplit, Finset.sum_range_add, sum_mul_range 432 h]
  have hleft : ∑ q ∈ Finset.range 432, ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 =
      h * sumSqList wList := by
    have hinner : ∀ q ∈ Finset.range 432,
        ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = h * (wList.getD q 0) ^ 2 := by
      intro q hq
      rw [Finset.mem_range] at hq
      have hs_eq : ∀ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = (wList.getD q 0) ^ 2 := by
        intro s hs
        rw [Finset.mem_range] at hs
        unfold phiH wVal
        have hdiv : (q * h + s) / h = q := by
          rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
        rw [hdiv, if_pos hq]
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sumSqList_eq_finset, hWListLen]
  have hright : ∑ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 =
      (N - 384 * h) * 10000000000 := by
    have hk_eq : ∀ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 = 10000000000 := by
      intro k _
      unfold phiH wVal
      have hge : 432 ≤ (432 * h + k) / h := by
        rw [Nat.mul_comm 432 h, Nat.mul_add_div hh]
        exact Nat.le_add_right 432 (k / h)
      rw [if_neg (by omega)]
      norm_num
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hleft, hright, hSumSqVal]
  zify [hN]
  ring

private lemma cover_single {N h x : ℕ} (hh : 1 ≤ h) (hx : x < N) :
    117600000 * h ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
  have hsplit1 : N + 48 * h = x + (48 * h + (N - x)) := by omega
  rw [hsplit1, Finset.sum_range_add]
  have hzero1 : ∑ j ∈ Finset.range x, phiH h j * UH h x j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero1, zero_add, Finset.sum_range_add]
  have hzero2 : ∑ k ∈ Finset.range (N - x), phiH h (x + (48 * h + k)) * UH h x (x + (48 * h + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero2, add_zero]
  have hact : ∑ u ∈ Finset.range (48 * h), phiH h (x + u) * UH h x (x + u) =
      ∑ u ∈ Finset.range (48 * h), wVal ((x + u) / h) * (u / h + 1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    unfold phiH UH
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [hact, sum_mul_range 48 h]
  set p := x / h
  set r := x % h
  have hr_lt : r < h := Nat.mod_lt x hh
  have hx_eq : h * p + r = x := Nat.div_add_mod x h
  have hinner : ∀ q ∈ Finset.range 48,
      ∑ s ∈ Finset.range h, wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) =
        (h - r) * ((q + 1) * wVal (p + q)) + r * ((q + 1) * wVal (p + 1 + q)) := by
    intro q _
    have hsplit_sum := Finset.sum_range_add
      (fun s => wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1)) (h - r) r
    rw [Nat.sub_add_cancel hr_lt.le] at hsplit_sum
    rw [hsplit_sum]
    have hs1 : ∀ s ∈ Finset.range (h - r),
        wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) = (q + 1) * wVal (p + q) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hd1 : (q * h + s) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + s)) / h = p + q := by
        have he : x + (q * h + s) = h * (p + q) + (r + s) := by
          rw [← hx_eq]
          ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    have hs2 : ∀ t ∈ Finset.range r,
        wVal ((x + (q * h + (h - r + t))) / h) * ((q * h + (h - r + t)) / h + 1) =
          (q + 1) * wVal (p + 1 + q) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hd1 : (q * h + (h - r + t)) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + (h - r + t))) / h = p + 1 + q := by
        have he : x + (q * h + (h - r + t)) = h * (p + 1 + q) + t := by
          have hr_add : r + (h - r) = h := Nat.add_sub_of_le hr_lt.le
          calc
            x + (q * h + (h - r + t)) = (h * p + r) + (q * h + ((h - r) + t)) := by rw [hx_eq]
            _ = h * p + q * h + (r + (h - r)) + t := by ring
            _ = h * p + q * h + h + t := by rw [hr_add]
            _ = h * (p + 1 + q) + t := by ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2,
      Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
      smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc1 := ramp_cover_block p
  have hc2 := ramp_cover_block (p + 1)
  nlinarith [Nat.sub_add_cancel hr_lt.le]

-- ============================================================================
-- Section 3: 1D Parseval Convolution Identity & Sidon Energy Bound
-- ============================================================================

private lemma parseval_conv_1d (g : ℕ → ℕ) :
    ∀ M : ℕ,
      2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
        ∑ v ∈ Finset.range M, g v ^ 2 =
      (∑ u ∈ Finset.range M, g u) ^ 2 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0
      simp [sq]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      rw [Finset.sum_Ico_succ_top hM1]
      have hsubM : M + 1 - M = 1 := by omega
      rw [hsubM, Finset.sum_range_one, zero_add]
      have hpeel : ∀ d ∈ Finset.Ico 1 M,
          ∑ v ∈ Finset.range (M + 1 - d), g (v + d) * g v =
            (∑ v ∈ Finset.range (M - d), g (v + d) * g v) + g M * g (M - d) := by
        intro d hd
        rw [Finset.mem_Ico] at hd
        have hlen : M + 1 - d = (M - d) + 1 := by omega
        rw [hlen, Finset.sum_range_succ, Nat.sub_add_cancel hd.2.le]
      rw [Finset.sum_congr rfl hpeel, Finset.sum_add_distrib]
      have hreflect : (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0 =
          g M * ∑ w ∈ Finset.range M, g w := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hstep := Finset.sum_range_succ (fun k => g M * g (M - 1 - k)) (M - 1)
        rw [Nat.sub_add_cancel hM1, Nat.sub_self (M - 1)] at hstep
        have heq_sum : ∑ k ∈ Finset.range (M - 1), g M * g (M - (1 + k)) =
            ∑ k ∈ Finset.range (M - 1), g M * g (M - 1 - k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 2
          omega
        rw [heq_sum, ← hstep, Finset.sum_range_reflect (fun w => g M * g w) M, ← Finset.mul_sum]
      have hcross : 2 * ((∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0) +
            ∑ v ∈ Finset.range (M + 1), g v ^ 2 =
          (2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            ∑ v ∈ Finset.range M, g v ^ 2) +
            2 * (g M * ∑ w ∈ Finset.range M, g w) + g M ^ 2 := by
        rw [Finset.sum_range_succ]
        linarith [hreflect]
      rw [hcross, ih, Finset.sum_range_succ]
      ring

private lemma sum_kern_linear (h : ℕ) (hh : 1 ≤ h) :
    ∑ u ∈ Finset.range (48 * h), (u / h + 1) = 1176 * h ∧
      ∑ u ∈ Finset.range (48 * h), (u / h + 1) ^ 2 = 38024 * h := by
  rw [sum_mul_range 48 h, sum_mul_range 48 h]
  have h1 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) = h * (q + 1) := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, (q * h + s) / h + 1 = q + 1 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = h * (q + 1) ^ 2 := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = (q + 1) ^ 2 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
  have c1 : ∑ q ∈ Finset.range 48, (q + 1) = 1176 := by decide
  have c2 : ∑ q ∈ Finset.range 48, (q + 1) ^ 2 = 38024 := by decide
  rw [c1, c2]
  exact ⟨mul_comm h 1176, mul_comm h 38024⟩

private def corrH (h d : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (48 * h - d), ((v + d) / h + 1) * (v / h + 1)

private lemma overlap_UH {N h x y : ℕ} (hxy : x ≤ y) (hy : y < N) :
    ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = corrH h (y - x) := by
  by_cases hd : 48 * h ≤ y - x
  · have hzeroL : ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold UH
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    have hzeroR : corrH h (y - x) = 0 := by
      unfold corrH
      rw [Nat.sub_eq_zero_of_le hd, Finset.range_zero, Finset.sum_empty]
    rw [hzeroL, hzeroR]
  · push Not at hd
    have hsplit1 : N + 48 * h = y + ((48 * h - (y - x)) + (N - x)) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hz1 : ∑ j ∈ Finset.range y, UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold UH
      rw [if_neg (by omega : ¬ (y ≤ j ∧ j < y + 48 * h)), mul_zero]
    rw [hz1, zero_add, Finset.sum_range_add]
    have hz2 : ∑ k ∈ Finset.range (N - x),
        UH h x (y + (48 * h - (y - x) + k)) * UH h y (y + (48 * h - (y - x) + k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold UH
      rw [if_neg (by omega : ¬ (x ≤ y + (48 * h - (y - x) + k) ∧
        y + (48 * h - (y - x) + k) < x + 48 * h)), zero_mul]
    rw [hz2, add_zero]
    unfold corrH
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    unfold UH
    rw [if_pos (by omega), if_pos (by omega)]
    have he1 : y + v - x = v + (y - x) := by omega
    have he2 : y + v - y = v := by omega
    rw [he1, he2]

private lemma sidon_ramp_energy_le {N h : ℕ} (hh : 1 ≤ h) {X : Finset ℕ}
    (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 ≤
      (1176 * h) ^ 2 + 38024 * h * X.card := by
  classical
  have hexp : ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 =
      ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    calc
      ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2
          = ∑ j ∈ Finset.range (N + 48 * h), ∑ x ∈ X, ∑ y ∈ X, UH h x j * UH h y j := by
            refine Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ j ∈ Finset.range (N + 48 * h), ∑ p ∈ X ×ˢ X, UH h p.1 j * UH h p.2 j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_product' _ _ _).symm
      _ = ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j :=
            Finset.sum_comm
  let P_lt := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let P_gt := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hpart1 : X ×ˢ X = X.diag ∪ (P_lt ∪ P_gt) := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, Finset.mem_product, Finset.mem_union, Finset.mem_diag,
      Finset.mem_filter]
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, hlt⟩)
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, hgt⟩)
    · rintro (⟨ha, rfl⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩)
      · exact ⟨ha, ha⟩
      · exact ⟨ha, hb⟩
      · exact ⟨ha, hb⟩
  have hdisj1 : Disjoint X.diag (P_lt ∪ P_gt) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hd hu
    simp only [P_lt, P_gt, Finset.mem_diag, Finset.mem_union, Finset.mem_filter] at hd hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    omega
  rw [hexp, hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  obtain ⟨hlin1, hlin2⟩ := sum_kern_linear h hh
  have hdiag : ∑ p ∈ X.diag, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      X.card * (38024 * h) := by
    rw [Finset.sum_diag]
    have hx_eq : ∀ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h x j = 38024 * h := by
      intro x hx
      rw [overlap_UH le_rfl (Finset.mem_range.mp (hX hx)), Nat.sub_self]
      unfold corrH
      simpa [sq] using hlin2
    rw [Finset.sum_congr rfl hx_eq, Finset.sum_const, smul_eq_mul]
  have hsym : ∑ p ∈ P_gt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [P_gt, hp.1.1, hp.1.2, hp.2], rfl⟩
    · intro p _
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let P_act := P_lt.filter (fun p => p.2 - p.1 < 48 * h)
  have hlt_eq : ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_act, corrH h (p.2 - p.1) := by
    have h1 : ∀ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
        corrH h (p.2 - p.1) := by
      intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact overlap_UH hp.2.le (Finset.mem_range.mp (hX hp.1.2))
    rw [Finset.sum_congr rfl h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hge : 48 * h ≤ p.2 - p.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hlt⟩)
    unfold corrH
    rw [Nat.sub_eq_zero_of_le hge, Finset.range_zero, Finset.sum_empty]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P_act : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [P_act, P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have := Finset.IsSidon.eq_of_tsub hSidon h₁.1.1.2 h₁.1.1.1 h₂.1.1.2 h₂.1.1.1 h₁.1.2 h₂.1.2 heq
    exact Prod.ext this.2 this.1
  have himg_sub : P_act.image (fun p => p.2 - p.1) ⊆ Finset.Ico 1 (48 * h) := by
    intro d hd
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
    simp only [P_act, P_lt, Finset.mem_filter] at hp
    exact Finset.mem_Ico.mpr ⟨by omega, hp.2⟩
  have hoff_le : ∑ p ∈ P_act, corrH h (p.2 - p.1) ≤ ∑ d ∈ Finset.Ico 1 (48 * h), corrH h d := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset himg_sub
  have hparseval := parseval_conv_1d (fun u => u / h + 1) (48 * h)
  rw [hlin1, hlin2] at hparseval
  have hcorr_eq : ∑ d ∈ Finset.Ico 1 (48 * h),
      ∑ v ∈ Finset.range (48 * h - d), ((v + d) / h + 1) * (v / h + 1) =
        ∑ d ∈ Finset.Ico 1 (48 * h), corrH h d := rfl
  rw [hcorr_eq] at hparseval
  rw [hdiag, hsym, hlt_eq]
  nlinarith

-- ============================================================================
-- Section 4: Cauchy-Schwarz, Polynomial Bound, and Diameter Theorem
-- ============================================================================

private lemma cauchy_schwarz_nat (M : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range M, f i * g i) ^ 2 ≤
      (∑ i ∈ Finset.range M, f i ^ 2) * (∑ i ∈ Finset.range M, g i ^ 2) := by
  have hZ : (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2 ≤
      (∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ i ∈ Finset.range M, (g i : ℤ) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 =
        2 * ((∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ j ∈ Finset.range M, (g j : ℤ) ^ 2) -
          (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f x : ℤ) * (g y : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s2 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f y : ℤ) * (g x : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        rw [Finset.sum_comm]
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s3 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
          2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
          2 * (∑ x ∈ Finset.range M, (f x : ℤ) * (g x : ℤ)) ^ 2 := by
        have hinner : ∀ x ∈ Finset.range M,
            ∑ y ∈ Finset.range M, 2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
              2 * ((f x : ℤ) * (g x : ℤ)) * ∑ y ∈ Finset.range M, (f y : ℤ) * (g y : ℤ) := by
          intro x _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum, sq]
        ring
      rw [s1, s2, s3]
      ring
    linarith
  exact_mod_cast hZ

private theorem single_scalar_ramp_poly_bound {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N)
    {X : Finset ℕ} (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    35280000000000 * h * X.card ^ 2 ≤
      (10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card) := by
  let G : ℕ → ℕ := fun j => ∑ x ∈ X, UH h x j
  have hcov_sum : 117600000 * h * X.card ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j := by
    have hcomm : ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j =
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcomm]
    have hle : ∑ _x ∈ X, 117600000 * h ≤
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j :=
      Finset.sum_le_sum fun x hx => cover_single hh (Finset.mem_range.mp (hX hx))
    simpa [mul_comm] using hle
  have hcs := cauchy_schwarz_nat (N + 48 * h) (phiH h) G
  have hsq_cov : (117600000 * h * X.card) ^ 2 ≤
      (∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2) *
        (∑ j ∈ Finset.range (N + 48 * h), (G j) ^ 2) :=
    (Nat.pow_le_pow_left hcov_sum 2).trans hcs
  rw [sum_phiH_sq hh hN] at hsq_cov
  have henergy := sidon_ramp_energy_le hh hSidon hX
  have hprod := hsq_cov.trans (Nat.mul_le_mul_left _ henergy)
  have hdiv : (392 * h) * (35280000000000 * h * X.card ^ 2) ≤
      (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by
    calc
      (392 * h) * (35280000000000 * h * X.card ^ 2) = (117600000 * h * X.card) ^ 2 := by ring
      _ ≤ (10000000000 * N + 323344570461 * h) * ((1176 * h) ^ 2 + 38024 * h * X.card) := hprod
      _ = (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hdiv (by omega)

private theorem sidon_diameter_k48_ramp {A : Finset ℕ} (hSidon : IsSidon (A : Set ℕ))
    (hk : 1000000000 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧
      500 * A.card ^ 2 ≤ 500 * (b - a + 1) + 943 * A.card * Nat.sqrt A.card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := Finset.min'_mem A hne
  have hb : b ∈ A := Finset.max'_mem A hne
  refine ⟨a, ha, b, hb, Finset.min'_le A b hb, ?_⟩
  set k := A.card
  set M := b - a
  set N := M + 1
  by_cases hNk : k ^ 2 ≤ N
  · omega
  · push Not at hNk
    let X := A.image (fun x => x - a)
    have hX_sub : X ⊆ Finset.range N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h1 := Finset.min'_le A x hx
      have h2 := Finset.le_max' A x hx
      exact Finset.mem_range.mpr (by omega)
    have hX_card : X.card = k := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A x₂ hx₂
      change x₁ - a = x₂ - a at heq
      omega
    have hX_sidon : IsSidon (X : Set ℕ) := by
      intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hv₂
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A y₁ hy₁
      have h3 := Finset.min'_le A x₂ hx₂
      have h4 := Finset.min'_le A y₂ hy₂
      have hsumA : x₁ + x₂ = y₁ + y₂ := by omega
      rcases hSidon x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsumA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have helem := Erdos30.erdos_30.variants.elementary_difference_count X M hX_sidon hX_sub
    rw [hX_card] at helem
    set s := Nat.sqrt k
    have hs_sq : s ^ 2 ≤ k := Nat.sqrt_le' k
    have hk_lt_s : k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' k
    have hs_ge : 31622 ≤ s := Nat.le_sqrt.mpr (by omega)
    set h := (2917 * k * s) / 100000
    have hh_hi : 100000 * h ≤ 2917 * k * s := Nat.mul_div_le _ _
    have hh_lo : 2917 * k * s < 100000 * (h + 1) := by
      have := Nat.div_add_mod (2917 * k * s) 100000
      have := Nat.mod_lt (2917 * k * s) (by decide : 0 < 100000)
      omega
    have hs_le_h : s ≤ h := by
      have : 100000 * s ≤ 2917 * k * s := by
        have h1 : 100000 ≤ 2917 * k := by omega
        exact Nat.mul_le_mul_right s h1
      omega
    have hh1 : 1 ≤ h := by omega
    have h384 : 384 * h ≤ N := by
      have hks : 25 * s ≤ k - 1 := by
        zify [show 1 ≤ k by omega]
        nlinarith [hs_sq, hs_ge]
      have h1 : 100000 * (2 * (384 * h)) ≤ 100000 * (25 * (k * s)) := by
        calc
          100000 * (2 * (384 * h)) = 768 * (100000 * h) := by ring
          _ ≤ 768 * (2917 * k * s) := Nat.mul_le_mul_left 768 hh_hi
          _ = 2240256 * (k * s) := by ring
          _ ≤ 2500000 * (k * s) := Nat.mul_le_mul_right (k * s) (by norm_num)
          _ = 100000 * (25 * (k * s)) := by ring
      have h2 : 2 * (384 * h) ≤ 25 * (k * s) :=
        Nat.le_of_mul_le_mul_left h1 (by norm_num : 0 < 100000)
      have h3 : 25 * (k * s) ≤ 2 * M := by
        calc
          25 * (k * s) = k * (25 * s) := by ring
          _ ≤ k * (k - 1) := Nat.mul_le_mul_left k hks
          _ ≤ 2 * M := helem
      omega
    have hpoly := single_scalar_ramp_poly_bound hh1 h384 hX_sidon hX_sub
    rw [hX_card] at hpoly
    -- Fast, heartbeat-light integer calc chain (no giant Simplex!)
    have hNk3 : N * k ≤ k ^ 3 := by
      have := Nat.mul_le_mul_right k hNk.le
      simpa [pow_succ, sq, mul_assoc] using this
    have hk_s : k ≤ s * (s + 2) := by nlinarith
    have hk3_bound : 2917 * k ^ 3 ≤ 100000 * ((h + 1) * k * (s + 2)) := by
      calc
        2917 * k ^ 3 = 2917 * (k ^ 2 * k) := by ring
        _ ≤ 2917 * (k ^ 2 * (s * (s + 2))) := Nat.mul_le_mul_left 2917 (Nat.mul_le_mul_left (k ^ 2) hk_s)
        _ = (2917 * k * s) * (k * (s + 2)) := by ring
        _ ≤ (100000 * (h + 1)) * (k * (s + 2)) := Nat.mul_le_mul_right _ hh_lo.le
        _ = 100000 * ((h + 1) * k * (s + 2)) := by ring
    have hh2_bound : 100000 * h ^ 2 ≤ 2917 * (h * k * s) := by
      calc
        100000 * h ^ 2 = h * (100000 * h) := by ring
        _ ≤ h * (2917 * k * s) := Nat.mul_le_mul_left h hh_hi
        _ = 2917 * (h * k * s) := by ring
    have hexpand_hks : (h + 1) * k * (s + 2) ≤ h * k * s + 5 * (h * k) := by
      have hks_hk : k * s ≤ h * k := by
        rw [mul_comm k s]
        exact Nat.mul_le_mul_right k hs_le_h
      have hk_hk : k ≤ h * k := Nat.le_mul_of_pos_left k hh1
      calc
        (h + 1) * k * (s + 2) = h * k * s + 2 * (h * k) + k * s + 2 * k := by ring
        _ ≤ h * k * s + 2 * (h * k) + h * k + 2 * (h * k) := by omega
        _ = h * k * s + 5 * (h * k) := by ring
    have h30000 : 30000 * (h * k) ≤ h * k * s := by
      have : 30000 ≤ s := by omega
      calc
        30000 * (h * k) = (h * k) * 30000 := mul_comm _ _
        _ ≤ (h * k) * s := Nat.mul_le_mul_left (h * k) this
        _ = h * k * s := by ring
    have hpoly_sub : 35280000000000 * h * (k ^ 2 - N) ≤
        970000000000 * (N * k) + 1140759644586408 * h ^ 2 + 31364423334717 * (h * k) := by
      zify [hNk.le] at hpoly ⊢
      linarith [show (10000000000 * (N : ℤ) + 323344570461 * h) * (3528 * h + 97 * k) =
        35280000000000 * h * N + 970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
          31364423334717 * (h * k) by ring,
        show 35280000000000 * (h : ℤ) * (k ^ 2 - N) =
          35280000000000 * h * k ^ 2 - 35280000000000 * h * N by ring]
    have hscaled : 10291176000000000000000 * h * (k ^ 2 - N) ≤
        19408597191465196580712 * (h * k * s) := by
      calc
        10291176000000000000000 * h * (k ^ 2 - N)
            = 291700000 * (35280000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 291700000 * (970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
              31364423334717 * (h * k)) := Nat.mul_le_mul_left _ hpoly_sub
        _ = 97000000000000000 * (2917 * (N * k)) +
              3327595883258552136 * (100000 * h ^ 2) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 97000000000000000 * (2917 * k ^ 3) +
              3327595883258552136 * (2917 * (h * k * s)) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
            · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2917 hNk3)
            · exact Nat.mul_le_mul_left _ hh2_bound
        _ ≤ 97000000000000000 * (100000 * ((h + 1) * k * (s + 2))) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq (by ring))) le_rfl
            exact Nat.mul_le_mul_left _ hk3_bound
        _ = 9700000000000000000000 * ((h + 1) * k * (s + 2)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 9700000000000000000000 * (h * k * s + 5 * (h * k)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hexpand_hks) le_rfl) le_rfl
        _ = 19406597191465196580712 * (h * k * s) +
              57649002286736948900000 * (h * k) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              60000000000000000000000 * (h * k) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_right (h * k) (by norm_num))
        _ = 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (30000 * (h * k)) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (h * k * s) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h30000)
        _ = 19408597191465196580712 * (h * k * s) := by ring
    have hmul500 : (10291176000000000000000 * h) * (500 * (k ^ 2 - N)) ≤
        (10291176000000000000000 * h) * (943 * k * s) := by
      calc
        (10291176000000000000000 * h) * (500 * (k ^ 2 - N))
            = 500 * (10291176000000000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 500 * (19408597191465196580712 * (h * k * s)) := Nat.mul_le_mul_left 500 hscaled
        _ = 9704298595732598290356000 * (h * k * s) := by ring
        _ ≤ 9704578968000000000000000 * (h * k * s) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = (10291176000000000000000 * h) * (943 * k * s) := by ring
    have hpos_fac : 0 < 10291176000000000000000 * h := Nat.mul_pos (by norm_num) hh1
    have hdiv := Nat.le_of_mul_le_mul_left hmul500 hpos_fac
    have hsub_eq : 500 * (k ^ 2 - N) + 500 * N = 500 * k ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hNk.le]
    linarith

private lemma close_eps_gt_half {ε : ℝ} (hε : (1 : ℝ) / 2 < ε) :
    ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
      ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - a := by
  have hη : 0 < ε - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (3 : ℝ))
  refine ⟨max 1000000000 L, fun A hSidon hK => ?_⟩
  have hk1 : 1000000000 ≤ A.card := (le_max_left _ _).trans hK
  have hkL : L ≤ A.card := (le_max_right _ _).trans hK
  obtain ⟨a, ha, b, hb, hba, hdiam⟩ := sidon_diameter_k48_ramp hSidon hk1
  refine ⟨a, ha, b, hb, ?_⟩
  set k := A.card
  have hdiamR : 500 * (k : ℝ) ^ 2 ≤
      500 * ((b : ℝ) - (a : ℝ) + 1) + 943 * (k : ℝ) * (Nat.sqrt k : ℝ) := by
    have hcast : ((500 * k ^ 2 : ℕ) : ℝ) ≤
        ((500 * (b - a + 1) + 943 * k * Nat.sqrt k : ℕ) : ℝ) := Nat.cast_le.mpr hdiam
    push_cast [Nat.cast_sub hba] at hcast
    linarith
  have hs_le_sqrt : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1_le_ksqrt : (1 : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hs1R : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      simpa using Real.sqrt_le_sqrt hk1R
    nlinarith
  have hpow3 : 3 * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (k : ℝ) ^ (1 + ε) := by
    have h3 : (3 : ℝ) ≤ (k : ℝ) ^ (ε - (1 : ℝ) / 2) := hL k hkL
    have h32 : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one]
        _ = (k : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hk_pos _ _).symm
        _ = (k : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    rw [h32]
    calc
      3 * (k : ℝ) ^ ((3 : ℝ) / 2)
          ≤ (k : ℝ) ^ (ε - (1 : ℝ) / 2) * (k : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hk_pos.le _)
      _ = (k : ℝ) ^ ((ε - (1 : ℝ) / 2) + (3 : ℝ) / 2) := (Real.rpow_add hk_pos _ _).symm
      _ = (k : ℝ) ^ (1 + ε) := by ring_nf
  have h943 : 943 * (k : ℝ) * (Nat.sqrt k : ℝ) ≤ 943 * (k : ℝ) * Real.sqrt (k : ℝ) :=
    mul_le_mul_of_nonneg_left hs_le_sqrt (by positivity)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R1.H3 := by
  intro h1 h2 ε hε
  by_cases hhalf : (1 : ℝ) / 2 < ε
  · obtain ⟨K, hK⟩ := close_eps_gt_half hhalf
    exact ⟨K, fun A hSidon hcard _ => hK A hSidon hcard⟩
  · have hhalf' : ε ≤ (1 : ℝ) / 2 := not_lt.mp hhalf
    by_cases hquarter : (1 : ℝ) / 4 < ε
    · exact h1 ε hquarter hhalf'
    · exact h2 ε hε (not_lt.mp hquarter)

end Proof

end OMA.R_Erdos30_erdos_30_R1_H2_R1_H3_R1
