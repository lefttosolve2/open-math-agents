import OMAStatements.S_mo_108189

-- Crux: for every n : ℕ, center : Vertex n and r : ℕ, the induced
-- volume of hammingBall center r is 2 * n * ∑ j ∈ Finset.range r,
-- (n - 1).choose j, and its boundary has n * (n - 1).choose r edges.

namespace OMA
open S_mo_108189
open scoped BigOperators

private def flipBit {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n :=
  Function.update x i (! x i)

private theorem flipBit_at {n : ℕ} (x : Vertex n) (i : Fin n) :
    flipBit x i i = ! x i := by simp [flipBit]

private theorem flipBit_away {n : ℕ} (x : Vertex n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by simp [flipBit, h]

private theorem diff_flipBit {n : ℕ} (x : Vertex n) (i : Fin n) :
    (Finset.univ.filter fun j => x j ≠ flipBit x i j) = {i} := by
  ext j
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [flipBit_at, hx]
  · simp [flipBit_away x h, h]

private theorem hamming_flipBit {n : ℕ} (x : Vertex n) (i : Fin n) :
    hamming x (flipBit x i) = 1 := by
  simp [hamming, diff_flipBit]

private theorem exists_flipBit {n : ℕ} {x y : Vertex n} (h : hamming x y = 1) :
    ∃ i, y = flipBit x i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  have hj : x j ≠ y j ↔ j = i := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      using Finset.ext_iff.mp hi j
  by_cases hji : j = i
  · subst j
    rw [flipBit_at]
    have hne := hj.mpr rfl
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rw [flipBit_away x hji]
    exact (not_ne_iff.mp (fun hh => hji (hj.mp hh))).symm

private theorem flipBit_inj {n : ℕ} {x : Vertex n} {i j : Fin n}
    (h : flipBit x i = flipBit x j) : i = j := by
  have hi := diff_flipBit x i
  rw [h, diff_flipBit] at hi
  simpa using hi.symm

private theorem edge_card {n : ℕ} (P : Vertex n → Vertex n → Prop)
    [∀ x y, Decidable (P x y)] :
    ((Finset.univ : Finset (Vertex n × Vertex n)).filter
      (fun xy => hamming xy.1 xy.2 = 1 ∧ P xy.1 xy.2)).card =
      ∑ i : Fin n, ((Finset.univ : Finset (Vertex n)).filter
        (fun x => P x (flipBit x i))).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun ix _ => (ix.2, flipBit ix.2 ix.1))
  · rintro ⟨i, x⟩ hx
    simpa [hamming_flipBit] using hx
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
    have hxy : x = y := congrArg Prod.fst h
    subst y
    have hij : i = j := flipBit_inj (congrArg Prod.snd h)
    subst j
    rfl
  · rintro ⟨x, y⟩ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := exists_flipBit hy.1
    exact ⟨⟨i, x⟩, by simpa using hy.2, rfl⟩

private theorem volume_card {n : ℕ} (S : Finset (Vertex n)) :
    inducedVolume S = ∑ i : Fin n, ((Finset.univ : Finset (Vertex n)).filter
      (fun x => x ∈ S ∧ flipBit x i ∈ S)).card := by
  unfold inducedVolume
  rw [← edge_card (fun x y => x ∈ S ∧ y ∈ S)]
  apply congrArg Finset.card
  ext xy
  simp [inducedVolume, and_comm, and_left_comm]

private theorem boundary_card {n : ℕ} (S : Finset (Vertex n)) :
    boundaryEdges S = ∑ i : Fin n, ((Finset.univ : Finset (Vertex n)).filter
      (fun x => x ∈ S ∧ flipBit x i ∉ S)).card := by
  unfold boundaryEdges
  rw [← edge_card (fun x y => x ∈ S ∧ y ∉ S)]
  apply congrArg Finset.card
  ext xy
  simp [boundaryEdges, and_comm, and_left_comm]

private def diffSet {n : ℕ} (center x : Vertex n) : Finset (Fin n) :=
  Finset.univ.filter fun i => center i ≠ x i

private def ofDiff {n : ℕ} (center : Vertex n) (A : Finset (Fin n)) : Vertex n :=
  fun i => if i ∈ A then ! center i else center i

private theorem mem_diffSet {n : ℕ} (center x : Vertex n) (i : Fin n) :
    i ∈ diffSet center x ↔ center i ≠ x i := by simp [diffSet]

private theorem diffSet_ofDiff {n : ℕ} (center : Vertex n) (A : Finset (Fin n)) :
    diffSet center (ofDiff center A) = A := by
  ext i
  by_cases hi : i ∈ A <;> cases hc : center i <;> simp [mem_diffSet, ofDiff, hi, hc]

private theorem ofDiff_diffSet {n : ℕ} (center x : Vertex n) :
    ofDiff center (diffSet center x) = x := by
  funext i
  cases hc : center i <;> cases hx : x i <;> simp [mem_diffSet, ofDiff, hc, hx]

private theorem card_slice {n : ℕ} (center : Vertex n) (i : Fin n) (b : Bool)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Vertex n)).filter (fun x =>
      (i ∈ diffSet center x ↔ b = true) ∧ P ((diffSet center x).erase i))).card =
    (((Finset.univ.erase i).powerset).filter P).card := by
  have reconstruct (x : Vertex n) (hx : i ∈ diffSet center x ↔ b = true) :
      (if b then insert i ((diffSet center x).erase i) else (diffSet center x).erase i) =
        diffSet center x := by
    cases b
    · simpa using Finset.erase_eq_of_notMem (by simpa using hx)
    · simpa using Finset.insert_erase (by simpa using hx)
  apply Finset.card_bij (fun x _ => (diffSet center x).erase i)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩),
      (Finset.mem_filter.mp hx).2.2⟩
  · intro x hx y hy heq
    have h := reconstruct x (Finset.mem_filter.mp hx).2.1
    rw [heq, reconstruct y (Finset.mem_filter.mp hy).2.1] at h
    simpa only [ofDiff_diffSet] using congrArg (ofDiff center) h.symm
  · intro A hA
    have hAi : i ∉ A := fun hi =>
      Finset.notMem_erase i _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hi)
    refine ⟨ofDiff center (if b then insert i A else A), ?_, ?_⟩
    · cases b <;> simp [diffSet_ofDiff, hAi, Finset.erase_eq_of_notMem hAi,
        (Finset.mem_filter.mp hA).2]
    · cases b <;> simp [diffSet_ofDiff, hAi, Finset.erase_eq_of_notMem hAi]

private theorem card_prefix {α : Type*} (S : Finset α) (r : ℕ) :
    (S.powerset.filter (fun A => A.card < r)).card =
      ∑ j ∈ Finset.range r, S.card.choose j := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.card_powersetCard]
    have hu : S.powerset.filter (fun A => A.card < r + 1) =
        S.powerset.filter (fun A => A.card < r) ∪ S.powersetCard r := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · exact Or.inl ⟨hsub, h⟩
        · exact Or.inr ⟨hsub, h⟩
      · rintro (⟨hsub, hlt⟩ | ⟨hsub, heq⟩) <;> exact ⟨hsub, by omega⟩
    rw [hu, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun A hA hB =>
      (Finset.mem_filter.mp hA).2.ne (Finset.mem_powersetCard.mp hB).2

private theorem diff_erase_flip {n : ℕ} (center x : Vertex n) (i : Fin n) :
    (diffSet center (flipBit x i)).erase i = (diffSet center x).erase i := by
  ext j
  by_cases h : j = i
  · simp [h]
  · simp [h, mem_diffSet, flipBit_away x h]

private theorem mem_diff_flip {n : ℕ} (center x : Vertex n) (i : Fin n) :
    i ∈ diffSet center (flipBit x i) ↔ i ∉ diffSet center x := by
  cases hc : center i <;> cases hx : x i <;> simp [mem_diffSet, flipBit_at, hc, hx]

private theorem card_diff_erase {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    A.card = (A.erase i).card + if i ∈ A then 1 else 0 := by
  by_cases h : i ∈ A
  · simpa [h, Finset.insert_erase h] using
      Finset.card_insert_of_notMem (Finset.notMem_erase i A)
  · simp [h, Finset.erase_eq_of_notMem h]

private theorem ball_pair {n : ℕ} (center x : Vertex n) (i : Fin n) (r : ℕ) :
    (x ∈ hammingBall center r ∧ flipBit x i ∈ hammingBall center r) ↔
      ((diffSet center x).erase i).card < r := by
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  change (diffSet center x).card ≤ r ∧ (diffSet center (flipBit x i)).card ≤ r ↔ _
  rw [card_diff_erase (diffSet center x) i, card_diff_erase (diffSet center (flipBit x i)) i,
    diff_erase_flip]
  by_cases h : i ∈ diffSet center x <;> simp [mem_diff_flip, h] <;> omega

private theorem ball_out {n : ℕ} (center x : Vertex n) (i : Fin n) (r : ℕ) :
    (x ∈ hammingBall center r ∧ flipBit x i ∉ hammingBall center r) ↔
      (i ∈ diffSet center x ↔ false = true) ∧ ((diffSet center x).erase i).card = r := by
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  change (diffSet center x).card ≤ r ∧ ¬ (diffSet center (flipBit x i)).card ≤ r ↔ _
  rw [card_diff_erase (diffSet center x) i, card_diff_erase (diffSet center (flipBit x i)) i,
    diff_erase_flip]
  by_cases h : i ∈ diffSet center x <;> simp [mem_diff_flip, h] <;> omega

private theorem ball_counts (n : ℕ) (center : Vertex n) (r : ℕ) :
    inducedVolume (hammingBall center r) = 2 * n * ∑ j ∈ Finset.range r, (n - 1).choose j ∧
    boundaryEdges (hammingBall center r) = n * (n - 1).choose r := by
  have erase_card (i : Fin n) : (Finset.univ.erase i).card = n - 1 := by
    simp [Finset.card_erase_of_mem]
  have volume_term (i : Fin n) :
      ((Finset.univ : Finset (Vertex n)).filter
        (fun x => x ∈ hammingBall center r ∧ flipBit x i ∈ hammingBall center r)).card =
        2 * ∑ j ∈ Finset.range r, (n - 1).choose j := by
    have hf : (Finset.univ.filter fun x => x ∈ hammingBall center r ∧
        flipBit x i ∈ hammingBall center r) =
        Finset.univ.filter (fun x => ((diffSet center x).erase i).card < r) :=
      Finset.filter_congr fun x _ => ball_pair center x i r
    rw [hf]
    rw [← Finset.card_filter_add_card_filter_not
      (p := fun x : Vertex n => i ∈ diffSet center x)]
    simp only [Finset.filter_filter]
    have htrue : (Finset.univ.filter fun x : Vertex n =>
        ((diffSet center x).erase i).card < r ∧ i ∈ diffSet center x) =
        Finset.univ.filter (fun x => (i ∈ diffSet center x ↔ true = true) ∧
          ((diffSet center x).erase i).card < r) := by ext x; simp [and_comm]
    have hfalse : (Finset.univ.filter fun x : Vertex n =>
        ((diffSet center x).erase i).card < r ∧ i ∉ diffSet center x) =
        Finset.univ.filter (fun x => (i ∈ diffSet center x ↔ false = true) ∧
          ((diffSet center x).erase i).card < r) := by ext x; simp [and_comm]
    rw [htrue, hfalse, card_slice center i true (fun A => A.card < r),
      card_slice center i false (fun A => A.card < r), card_prefix, erase_card, two_mul]
  have boundary_term (i : Fin n) :
      ((Finset.univ : Finset (Vertex n)).filter
        (fun x => x ∈ hammingBall center r ∧ flipBit x i ∉ hammingBall center r)).card =
        (n - 1).choose r := by
    rw [Finset.filter_congr (fun x _ => ball_out center x i r), card_slice center i false (fun A => A.card = r)]
    have heq : (Finset.univ.erase i).powerset.filter (fun A => A.card = r) =
        (Finset.univ.erase i).powersetCard r := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, erase_card]
  constructor
  · rw [volume_card, Finset.sum_congr rfl (fun i _ => volume_term i)]
    simp
    ring
  · rw [boundary_card, Finset.sum_congr rfl (fun i _ => boundary_term i)]
    simp

private theorem total_volume (n : ℕ) :
    inducedVolume (Finset.univ : Finset (Vertex n)) = n * 2 ^ n := by
  rw [volume_card]
  simp [Fintype.card_fun]

private theorem coordinate_counts (d : ℕ) :
    inducedVolume (coordinateHalf d) = (d + 1) * 2 ^ (d + 1) ∧
      boundaryEdges (coordinateHalf d) = 2 ^ (d + 1) := by
  let S := coordinateHalf d
  let center : Vertex (d + 2) := fun _ => false
  have hm (x : Vertex (d + 2)) : x ∈ S ↔ x 0 = false := by simp [S, coordinateHalf]
  have hcard : S.card = 2 ^ (d + 1) := by
    have hf : S = Finset.univ.filter (fun x =>
        (0 ∈ diffSet center x ↔ false = true) ∧ True) := by
      ext x
      cases hx : x 0 <;> simp [hm, hx, center, mem_diffSet]
    rw [hf]
    change _ = _
    rw [card_slice center 0 false (fun _ => True)]
    simp [Finset.card_powerset, Finset.card_erase_of_mem, Nat.add_sub_assoc]
  have hflip (x : Vertex (d + 2)) : flipBit x 0 ∈ S ↔ x ∉ S := by
    simp only [hm, flipBit_at]
    cases hx : x 0 <;> simp [hx]
  have hsame (x : Vertex (d + 2)) (i : Fin (d + 2)) (hi : i ≠ 0) :
      flipBit x i ∈ S ↔ x ∈ S := by
    simp [hm, flipBit_away x (Ne.symm hi)]
  have hvol_zero : ((Finset.univ : Finset (Vertex (d + 2))).filter
      (fun x => x ∈ S ∧ flipBit x 0 ∈ S)).card = 0 := by
    simp [hflip]
  have hvol (i : Fin (d + 2)) (hi : i ≠ 0) :
      Finset.card (Finset.univ.filter (fun x => x ∈ S ∧ flipBit x i ∈ S)) = S.card := by
    apply congrArg Finset.card
    ext x
    simp [hsame x i hi]
  have hbd_zero : ((Finset.univ : Finset (Vertex (d + 2))).filter
      (fun x => x ∈ S ∧ flipBit x 0 ∉ S)).card = S.card := by
    apply congrArg Finset.card
    ext x
    simp [hflip]
  have hbd (i : Fin (d + 2)) (hi : i ≠ 0) :
      Finset.card (Finset.univ.filter (fun x => x ∈ S ∧ flipBit x i ∉ S)) = 0 := by
    apply Finset.card_filter_eq_zero_iff.mpr
    intro x _ hx
    exact hx.2 ((hsame x i hi).mpr hx.1)
  change inducedVolume S = _ ∧ boundaryEdges S = _
  constructor
  · rw [volume_card, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), hvol_zero, add_zero]
    rw [Finset.sum_congr rfl (fun i hi => hvol i (Finset.ne_of_mem_erase hi)), hcard]
    simp [Finset.card_erase_of_mem, Nat.add_sub_assoc]
  · rw [boundary_card, Finset.sum_eq_single 0, hbd_zero, hcard]
    · exact fun i _ hi => hbd i hi
    · simp

private theorem coordinate_result (d : ℕ) :
    IsAdmissible (coordinateHalf d) ∧
      expansionRatio (coordinateHalf d) = 1 / ((d : ℝ) + 1) := by
  obtain ⟨hv, hb⟩ := coordinate_counts d
  have hpow : 0 < 2 ^ (d + 1) := by positivity
  constructor
  · rw [IsAdmissible, hv, total_volume]
    constructor
    · positivity
    · rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
      calc
        2 * ((d + 1) * 2 ^ (d + 1)) = (d + 1) * (2 ^ (d + 1) * 2) := by ring
        _ ≤ ((d + 1) + 1) * (2 ^ (d + 1) * 2) := Nat.mul_le_mul_right _ (by omega)
  · rw [expansionRatio, hv, hb, Nat.cast_mul]
    have hp : (0 : ℝ) < (↑(2 ^ (d + 1) : ℕ)) := by exact_mod_cast hpow
    push_cast
    field_simp

private def binPrefix (n r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, n.choose j

private theorem binPrefix_mono (n : ℕ) : Monotone (binPrefix n) := by
  intro r s hrs
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrs) (fun _ _ _ => Nat.zero_le _)

private theorem binPrefix_succ (n r : ℕ) :
    binPrefix n (r + 1) = binPrefix n r + n.choose r :=
  Finset.sum_range_succ _ _

private theorem binPrefix_pos (n : ℕ) {r : ℕ} (hr : 0 < r) : 0 < binPrefix n r := by
  have hone : binPrefix n 1 = 1 := by simp [binPrefix]
  have h := binPrefix_mono n (show 1 ≤ r by omega)
  rwa [hone] at h

private theorem binPrefix_reflect (n r : ℕ) (hr : r ≤ n + 1) :
    binPrefix n r + binPrefix n (n + 1 - r) = 2 ^ n := by
  let s := n + 1 - r
  have hsr : s + r = n + 1 := by dsimp [s]; omega
  have hsum : (∑ j ∈ Finset.range r, n.choose (s + j)) = binPrefix n r := by
    rw [← Finset.sum_range_reflect (fun j => n.choose (s+j)) r]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr := Finset.mem_range.mp hj
    rw [show s + (r - 1 - j) = n - j by omega]
    exact Nat.choose_symm (by omega)
  have ht := Finset.sum_range_add (fun j => n.choose j) s r
  rw [hsr, Nat.sum_range_choose, hsum] at ht
  change binPrefix n r + binPrefix n s = 2 ^ n
  exact (add_comm _ _).trans ht.symm

private theorem binPrefix_half (n r : ℕ) (hn : 0 < n) :
    2 * binPrefix n r ≤ 2 ^ n ↔ r ≤ (n + 1) / 2 := by
  let k := (n+1)/2
  have hk : k ≤ n := by dsimp [k]; omega
  have hmed := binPrefix_reflect n k (by omega)
  have hnext := binPrefix_reflect n (k+1) (by omega)
  have hle₁ : binPrefix n k ≤ binPrefix n (n+1-k) :=
    binPrefix_mono n (by dsimp [k]; omega)
  have hle₂ : binPrefix n (n+1-(k+1)) ≤ binPrefix n k :=
    binPrefix_mono n (by dsimp [k]; omega)
  have hkpos : 0 < n.choose k := Nat.choose_pos hk
  have hstrict : binPrefix n k < binPrefix n (k+1) := by
    rw [binPrefix_succ]
    omega
  change 2 * binPrefix n r ≤ 2 ^ n ↔ r ≤ k
  constructor
  · intro h
    by_contra hnle
    have hh : binPrefix n (k+1) ≤ binPrefix n r := binPrefix_mono n (by omega)
    omega
  · intro h
    have hh := binPrefix_mono n h
    omega

private theorem choose_cross (n j r : ℕ) (hjr : j ≤ r) :
    n.choose (r+1) * n.choose j ≤ n.choose r * n.choose (j+1) := by
  have hcoef : 0 < (r+1)*(j+1) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hcoef
  calc
    (r+1)*(j+1)*(n.choose (r+1) * n.choose j) =
        (j+1)*(n-r)*(n.choose r * n.choose j) := by
      calc
        _ = (j+1) * (n.choose (r+1)*(r+1)) * n.choose j := by ring
        _ = _ := by rw [Nat.choose_succ_right_eq]; ring
    _ ≤ (r+1)*(n-j)*(n.choose r * n.choose j) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    _ = (r+1)*(j+1)*(n.choose r * n.choose (j+1)) := by
      calc
        _ = (r+1) * (n.choose j * (n-j)) * n.choose r := by ring
        _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

private theorem binRatio_step (n r : ℕ) (hr : 0 < r) :
    (n.choose (r+1) : ℝ) / (2 * (binPrefix n (r+1) : ℝ)) ≤
      (n.choose r : ℝ) / (2 * (binPrefix n r : ℝ)) := by
  have hp : (0 : ℝ) < (binPrefix n r : ℝ) := by exact_mod_cast binPrefix_pos n hr
  have hp' : (0 : ℝ) < (binPrefix n (r+1) : ℝ) := by
    exact_mod_cast binPrefix_pos n (Nat.succ_pos r)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hsum : n.choose (r+1) * binPrefix n r ≤ n.choose r * binPrefix n (r+1) := by
    calc
      n.choose (r+1) * binPrefix n r =
          ∑ j ∈ Finset.range r, n.choose (r+1) * n.choose j := by
        rw [binPrefix, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range r, n.choose r * n.choose (j+1) :=
        Finset.sum_le_sum fun j hj => choose_cross n j r (Nat.le_of_lt (Finset.mem_range.mp hj))
      _ ≤ n.choose r * binPrefix n (r+1) := by
        rw [← Finset.mul_sum, binPrefix, Finset.sum_range_succ']
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hcast : (n.choose (r+1) : ℝ) * (binPrefix n r : ℝ) ≤
      (n.choose r : ℝ) * (binPrefix n (r+1) : ℝ) := by exact_mod_cast hsum
  linarith only [hcast]

private theorem binRatio_anti (n r s : ℕ) (hr : 0 < r) (hrs : r ≤ s) :
    (n.choose s : ℝ) / (2 * (binPrefix n s : ℝ)) ≤
      (n.choose r : ℝ) / (2 * (binPrefix n r : ℝ)) := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih => exact (binRatio_step n s (by omega)).trans ih

private theorem central_square (m : ℕ) :
    (4 : ℝ) ^ m * (4 : ℝ) ^ m ≤
      (Nat.centralBinom m : ℝ) ^ 2 * (4 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hrec : ((m : ℝ) + 1) * (Nat.centralBinom (m+1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hpoly : ((m : ℝ) + 1)^2 * 16 * (4 * (m : ℝ) + 1) ≤
        4 * (2 * (m : ℝ) + 1)^2 * (4 * ((m : ℝ) + 1) + 1) := by
      have heq : 4 * (2 * (m : ℝ) + 1)^2 * (4 * ((m : ℝ) + 1) + 1) =
          ((m : ℝ) + 1)^2 * 16 * (4 * (m : ℝ) + 1) + 4 := by ring
      rw [heq]
      linarith
    apply le_of_mul_le_mul_left ?_ (show 0 < ((m : ℝ) + 1)^2 by positivity)
    push_cast
    rw [pow_succ (4 : ℝ)]
    calc
      _ = (((m : ℝ) + 1)^2 * 16) * ((4 : ℝ)^m * 4^m) := by ring
      _ ≤ (((m : ℝ) + 1)^2 * 16) * ((Nat.centralBinom m : ℝ)^2 * (4*(m : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Nat.centralBinom m : ℝ)^2 * (((m : ℝ)+1)^2 * 16 * (4*(m : ℝ)+1)) := by ring
      _ ≤ (Nat.centralBinom m : ℝ)^2 *
          (4 * (2*(m : ℝ)+1)^2 * (4*((m : ℝ)+1)+1)) :=
        mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = (((m : ℝ)+1) * (Nat.centralBinom (m+1) : ℝ))^2 *
          (4*((m : ℝ)+1)+1) := by rw [hrec]; ring
      _ = _ := by ring

private theorem central_large (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, 0 < m ∧ C * (4 : ℝ)^m < (2 * (m : ℝ)) * ((2*m).choose m : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C^2 + 1)
  have hmpos : 0 < m := by
    by_contra! h
    have he : m = 0 := by omega
    simp [he] at hm
    nlinarith [sq_nonneg C]
  refine ⟨m, hmpos, ?_⟩
  rw [← Nat.centralBinom_eq_two_mul_choose]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  have hcb : (0 : ℝ) < (Nat.centralBinom m : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hc : C^2 * (4 * (m : ℝ) + 1) < (2 * (m : ℝ))^2 := by
    calc
      _ < ((m : ℝ) - 1) * (4 * (m : ℝ) + 1) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  calc
    (C * (4 : ℝ)^m)^2 = C^2 * ((4 : ℝ)^m * 4^m) := by ring
    _ ≤ C^2 * ((Nat.centralBinom m : ℝ)^2 * (4 * (m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (central_square m) (sq_nonneg C)
    _ = (Nat.centralBinom m : ℝ)^2 * (C^2 * (4 * (m : ℝ) + 1)) := by ring
    _ < (Nat.centralBinom m : ℝ)^2 * (2 * (m : ℝ))^2 :=
      mul_lt_mul_of_pos_left hc (by positivity)
    _ = _ := by ring

private theorem ball_volume (d : ℕ) (center : Vertex (d + 2)) (r : ℕ) :
    inducedVolume (hammingBall center r) = (d + 2) * (2 * binPrefix (d+1) r) := by
  rw [(ball_counts (d+2) center r).1, show d+2-1 = d+1 by omega, binPrefix]
  ring

private theorem ball_admissible (d : ℕ) (center : Vertex (d + 2)) (r : ℕ) :
    IsAdmissible (hammingBall center r) ↔ 0 < r ∧ r ≤ (d+2)/2 := by
  have hbound :
      2 * ((d+2) * (2 * binPrefix (d+1) r)) ≤ (d+2) * 2^(d+2) ↔
        2 * binPrefix (d+1) r ≤ 2^(d+1) := by
    have hl : 2 * ((d+2) * (2 * binPrefix (d+1) r)) =
        (2*(d+2))*(2 * binPrefix (d+1) r) := by ring
    have hr : (d+2) * 2^(d+2) = (2*(d+2)) * 2^(d+1) := by
      rw [show d+2 = (d+1)+1 by omega, pow_succ]
      ring
    rw [hl, hr, Nat.mul_le_mul_left_iff (by positivity)]
  rw [IsAdmissible, ball_volume, total_volume, hbound, binPrefix_half _ _ (by omega)]
  change (0 < (d+2) * (2 * binPrefix (d+1) r) ∧ r ≤ (d+2)/2) ↔ _
  constructor
  · rintro ⟨hpos, hr⟩
    refine ⟨?_, hr⟩
    by_contra! h
    have hz : r = 0 := by omega
    subst r
    simp [binPrefix] at hpos
  · rintro ⟨hpos, hr⟩
    have hp := binPrefix_pos (d+1) hpos
    exact ⟨by positivity, hr⟩

private theorem ball_ratio (d : ℕ) (center : Vertex (d + 2)) (r : ℕ) (hr : 0 < r) :
    expansionRatio (hammingBall center r) =
      ((d+1).choose r : ℝ) / (2 * (binPrefix (d+1) r : ℝ)) := by
  rw [expansionRatio, ball_volume, (ball_counts (d+2) center r).2,
    show d+2-1 = d+1 by omega]
  push_cast
  have hp : (0 : ℝ) < (binPrefix (d+1) r : ℝ) := by
    exact_mod_cast binPrefix_pos (d+1) hr
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  field_simp <;> ring

private theorem median_result (d : ℕ) (center : Vertex (d + 2)) :
    let k := (d+2)/2
    IsAdmissible (hammingBall center k) ∧
      expansionRatio (hammingBall center k) =
        ((d+1).choose k : ℝ) / (2 * ∑ j ∈ Finset.range k, ((d+1).choose j : ℝ)) ∧
      (∀ r : ℕ, IsAdmissible (hammingBall center r) →
        expansionRatio (hammingBall center k) ≤ expansionRatio (hammingBall center r)) := by
  let k := (d+2)/2
  have hk : 0 < k := by dsimp [k]; omega
  refine ⟨(ball_admissible d center k).2 ⟨hk, le_rfl⟩, ?_, ?_⟩
  · simpa only [binPrefix, Nat.cast_sum] using ball_ratio d center k hk
  · intro r hr
    obtain ⟨hrpos, hkr⟩ := (ball_admissible d center r).1 hr
    rw [ball_ratio d center k hk, ball_ratio d center r hrpos]
    exact binRatio_anti _ _ _ hrpos hkr

private theorem separation (C : ℝ) (hC : 0 < C) : ∃ d : ℕ,
    ∀ (center : Vertex (d + 2)) (r : ℕ), IsAdmissible (hammingBall center r) →
      C * expansionRatio (coordinateHalf d) < expansionRatio (hammingBall center r) := by
  obtain ⟨m, hm, hlarge⟩ := central_large C hC
  let d := 2*m-1
  have hd1 : d+1 = 2*m := by dsimp [d]; omega
  have hk : (d+2)/2 = m := by dsimp [d]; omega
  have hdreal : (d : ℝ)+1 = 2*(m : ℝ) := by exact_mod_cast hd1
  have hprefix_nat : 2*binPrefix (2*m) m ≤ 2^(2*m) :=
    (binPrefix_half (2*m) m (by omega)).2 (by omega)
  have hprefix : 2*(binPrefix (2*m) m : ℝ) ≤ (4:ℝ)^m := by
    have hh : (2:ℝ)*(binPrefix (2*m) m : ℝ) ≤ (2:ℝ)^(2*m) := by exact_mod_cast hprefix_nat
    calc
      _ ≤ (2 : ℝ) ^ (2*m) := hh
      _ = _ := by rw [pow_mul]; norm_num
  have hppos : (0 : ℝ) < (binPrefix (2*m) m : ℝ) := by exact_mod_cast binPrefix_pos (2*m) hm
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨d, fun center r hr => ?_⟩
  apply lt_of_lt_of_le _ ((median_result d center).2.2 r hr)
  rw [(coordinate_result d).2, ball_ratio d center _ (by omega), hd1, hk, hdreal, mul_one_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  calc
    C * (2*(binPrefix (2*m) m : ℝ)) ≤ C * (4:ℝ)^m :=
      mul_le_mul_of_nonneg_left hprefix hC.le
    _ < (2*(m : ℝ)) * ((2*m).choose m : ℝ) := hlarge
    _ = _ := mul_comm _ _

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_108189.main := by
  exact ⟨coordinate_result, median_result, separation⟩
