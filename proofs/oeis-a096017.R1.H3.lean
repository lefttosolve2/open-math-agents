import OMAReductions.R_oeis_a096017_R1

private def hit (n a b : Nat) : Bool :=
  if a < b then
    let s := a*a + b*b
    if s + b*b < n then
      let c := (n-s).sqrt
      decide (s+c*c = n)
    else false
  else false

private def rowHits (n a : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => rowHits n a b + (hit n a (b+1)).toNat

private def gridHits (n top : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => gridHits n top a + rowHits n (a+1) top

private def single (n : Nat) : Bool :=
  n % 4 != 0 && gridHits n n.sqrt n.sqrt == 1

private def fits (n : ℕ) (p : ℕ × ℕ) : Prop :=
  let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
  p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n

private instance (n : ℕ) (p : ℕ × ℕ) : Decidable (fits n p) := by
  unfold fits
  infer_instance

private theorem hit_spec (n a b : ℕ) : hit n a b = true ↔ fits n (a,b) := by
  simp only [fits, hit, pow_two, Nat.sub_sub]
  by_cases hab : a < b
  · simp only [hab, if_true, true_and]
    by_cases h : a*a + b*b + b*b < n
    · simp only [h, if_true, decide_eq_true_eq]
      constructor
      · intro he
        refine ⟨Nat.mul_self_lt_mul_self_iff.mp ?_, he⟩
        omega
      · exact And.right
    · simp only [h, if_false, Bool.false_eq_true, false_iff, not_and]
      intro hbc he
      have := Nat.mul_self_lt_mul_self_iff.mpr hbc
      omega
  · simp [hab]

private theorem row_eq (n a top : ℕ) : rowHits n a top =
    ∑ b ∈ Finset.Icc 1 top, if fits n (a,b) then 1 else 0 := by
  induction top with
  | zero => simp [rowHits]
  | succ k ih =>
    rw [rowHits, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]
    by_cases h : fits n (a,k+1)
    · simp [h, (hit_spec ..).mpr h]
    · have h' : hit n a (k+1) = false := Bool.eq_false_iff.mpr (fun z => h ((hit_spec ..).mp z))
      simp [h, h']

private theorem grid_eq (n top k : ℕ) : gridHits n top k =
    ∑ a ∈ Finset.Icc 1 k, ∑ b ∈ Finset.Icc 1 top, if fits n (a,b) then 1 else 0 := by
  induction k with
  | zero => simp [gridHits]
  | succ k ih =>
    rw [gridHits, ih, row_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]

private theorem single_spec (n : ℕ) : single n = true ↔
    ¬ 4 ∣ n ∧ (((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fits n)).card = 1 := by
  simp only [single, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero, Finset.card_filter, Finset.sum_product, grid_eq]

private def squareBits : ℕ := 3852487334169269478406295387849913975618391752862011134710704969921363067821387174130970147033073480429786194188319459308549396315388726667588760123967779934351249754627950149215013421437202280075665727665225256665469069549723815840402548304396468167681871587992660711675809846394616890187833297375967042218199868484156090441384074019801770724895101866875688620306941312630634264327441777622779502035062444897600782237996751709385117511762790270050198886838110059597584924272166117697772579901043533634371004363923857790197246699835499040234959135387465787926060706212363604117191354571241136098182547942474259

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem squareBits_check :
    (List.range 2063).all (fun k => squareBits.testBit k == (k.sqrt*k.sqrt == k)) = true := by
  decide +kernel

private def quickHit (n a b : ℕ) : Bool :=
  if a < b then
    let s := a*a+b*b
    if s+b*b < n then squareBits.testBit (n-s) else false
  else false

private theorem quickHit_eq {n : ℕ} (hn : n ≤ 2062) (a b : ℕ) : quickHit n a b = hit n a b := by
  simp only [quickHit, hit]
  by_cases hab : a < b <;> simp only [hab, if_true, if_false]
  · by_cases h : a*a+b*b+b*b < n <;> simp only [h, if_true, if_false]
    · have hmem : n-(a*a+b*b) ∈ List.range 2063 := List.mem_range.mpr (by omega)
      have := beq_iff_eq.mp (List.all_eq_true.mp squareBits_check _ hmem)
      rw [this]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      omega

private def quickRow (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => quickRow n a b + (quickHit n a (b+1)).toNat

private theorem quickRow_eq (n a b : ℕ) (hn : n ≤ 2062) : quickRow n a b = rowHits n a b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [quickRow, rowHits, ih, quickHit_eq hn]

private def quickGrid (n top : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 =>
    let acc := quickGrid n top a
    if 2 ≤ acc then 2 else min 2 (acc + quickRow n (a+1) top)

private theorem quickGrid_eq (n top k : ℕ) (hn : n ≤ 2062) :
    quickGrid n top k = min 2 (gridHits n top k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [quickGrid, gridHits, ih, quickRow_eq _ _ _ hn]; split <;> omega

private def quickSingle (n : ℕ) : Bool :=
  n % 4 != 0 && quickGrid n n.sqrt n.sqrt == 1

private theorem quickSingle_eq (n : ℕ) (hn : n ≤ 2062) : quickSingle n = single n := by
  simp only [quickSingle, single, quickGrid_eq _ _ _ hn]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

private def listed : List ℕ := [14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
private theorem checked : (List.range 2063).all (fun n => quickSingle n == listed.contains n) = true := by
  decide +kernel

theorem OMA.solution :
    OMA.R_oeis_a096017_R1.H3 := by
  intro n hn
  have hn' : n ∈ List.range 2063 := List.mem_range.mpr (by omega)
  have heq : quickSingle n = listed.contains n := beq_iff_eq.mp (List.all_eq_true.mp checked n hn')
  rw [quickSingle_eq n hn] at heq
  apply Iff.trans (single_spec n).symm
  rw [heq, List.contains_iff_mem]
  simp only [listed, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
