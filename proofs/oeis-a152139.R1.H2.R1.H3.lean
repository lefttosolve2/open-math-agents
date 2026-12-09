import OMAReductions.R_oeis_a152139_R1_H2_R1

-- Credit: @pRizz
-- Binary autocorrelations reuse the checked proof credited below.


namespace UnborderedCorrelation

universe u v

/-- Suffix-prefix overlap, with both words represented by their length-n prefixes. -/
def Overlap {α : Type u} (n : ℕ) (x y : ℕ → α) (k : ℕ) : Prop :=
  k ≤ n ∧ ∀ j < k, x (n - k + j) = y j

def Unbordered {α : Type u} (n : ℕ) (x : ℕ → α) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → ¬ Overlap n x x k

def BinaryRecode (α : Type u) : Prop :=
  ∀ (n : ℕ) (x : ℕ → α), ∃ z : ℕ → Bool, ∀ k, Overlap n z z k ↔ Overlap n x x k

def SameProfile {α : Type u} {β : Type v} (n : ℕ) (x y : ℕ → α) (X Y : ℕ → β) : Prop :=
  ∀ k, (Overlap n X X k ↔ Overlap n x x k) ∧
       (Overlap n X Y k ↔ Overlap n x y k) ∧
       (Overlap n Y X k ↔ Overlap n y x k) ∧
       (Overlap n Y Y k ↔ Overlap n y y k)

private lemma same_self {α : Type u} {β : Type v} {n k : ℕ} {x : ℕ → α} {X : ℕ → β}
    (hx : Unbordered n x) (hX : Unbordered n X) :
    Overlap n X X k ↔ Overlap n x x k := by
  by_cases h0 : k = 0
  · subst k; simp [Overlap]
  by_cases hn : k = n
  · subst k; simp [Overlap]
  by_cases hlt : k < n
  · exact iff_of_false (hX _ (by omega) hlt) (hx _ (by omega) hlt)
  · exact iff_of_false (fun h => by have := h.1; omega) (fun h => by have := h.1; omega)

/-- At lengths at most an attained overlap, the cross profile is a border profile. -/
theorem overlap_iff_border {α : Type u} {n L k : ℕ} {x y : ℕ → α}
    (hL : Overlap n x y L) (hk : k ≤ L) :
    Overlap n x y k ↔ Overlap L y y k := by
  constructor
  · intro hx
    refine ⟨hk, fun j hj => ?_⟩
    have hm := hL.2 (L - k + j) (by omega)
    rw [show n - L + (L - k + j) = n - k + j by have := hL.1; omega, hx.2 j hj] at hm
    exact hm.symm
  · intro hy
    refine ⟨hk.trans hL.1, fun j hj => ?_⟩
    rw [show n - k + j = n - L + (L - k + j) by have := hL.1; omega,
      hL.2 (L - k + j) (by omega)]
    exact hy.2 j hj

private lemma border_congr {α : Type u} {n k : ℕ} {x y : ℕ → α}
    (agree : ∀ i < n, x i = y i) : Overlap n x x k ↔ Overlap n y y k := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun j hj => by rw [← agree (n - k + j) (by omega), ← agree j (by omega)]; exact h j hj⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun j hj => by rw [agree (n - k + j) (by omega), agree j (by omega)]; exact h j hj⟩

/-- Two opposite overlaps whose lengths add to more than n produce a self-overlap. -/
theorem opposite_overlap_sum_le {α : Type u} {n L R : ℕ} {x y : ℕ → α}
    (hx : Unbordered n x) (hl : L < n) (hr : R < n)
    (hL : Overlap n x y L) (hR : Overlap n y x R) : L + R ≤ n := by
  by_contra! h
  apply hx (L + R - n) (by omega) (by omega)
  refine ⟨by omega, fun j hj => ?_⟩
  rw [show n - (L + R - n) + j = n - L + (n - R + j) by omega,
      hL.2 (n - R + j) (by omega)]
  exact hR.2 j (by omega)

private lemma longest_overlap {α : Type u} (n : ℕ) (x y : ℕ → α) :
    ∃ L, Overlap n x y L ∧ ∀ k, Overlap n x y k → k ≤ L := by
  classical
  let hits := (Finset.range (n + 1)).filter (Overlap n x y)
  have h0 : 0 ∈ hits := by simp [hits, Overlap]
  let hne : hits.Nonempty := ⟨0, h0⟩
  refine ⟨hits.max' hne, (Finset.mem_filter.mp (Finset.max'_mem hits hne)).2, ?_⟩
  intro k hk
  exact Finset.le_max' hits k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk.1), hk⟩)

private lemma border_recode {α : Type u} (binary : BinaryRecode α) (n a b : ℕ)
    (different : a ≠ b) (x : ℕ → α) :
    ∃ y : ℕ → ℕ, (∀ i, y i = a ∨ y i = b) ∧ y (n - 1) = b ∧
      ∀ k, Overlap n y y k ↔ Overlap n x x k := by
  obtain ⟨g, hg⟩ := binary n x
  let paint (bit : Bool) := if bit = g (n - 1) then b else a
  have inj : Function.Injective paint := by
    intro x y h
    cases hgLast : g (n - 1) <;> cases x <;> cases y <;>
      simp_all [paint]
  refine ⟨fun i => paint (g i), fun i => ?_, by simp [paint], fun k => ?_⟩
  · by_cases h : g i = g (n - 1) <;> simp [paint, h]
  · rw [← hg k]
    exact ⟨fun h => ⟨h.1, fun i hi => inj (h.2 i hi)⟩,
      fun h => ⟨h.1, fun i hi => congrArg paint (h.2 i hi)⟩⟩

private lemma unbordered_of_markers {β : Type v} {n cut : ℕ} {f : ℕ → β}
    (pos : 0 < cut)
    (first : ∀ i < cut, f i ≠ f (n - 1))
    (second : ∀ i, cut ≤ i → i < n → f i ≠ f (cut - 1)) :
    Unbordered n f := by
  intro k hk hkn h
  by_cases hkc : k ≤ cut
  · have eq := h.2 (k - 1) (by omega)
    rw [show n - k + (k - 1) = n - 1 by omega] at eq
    exact first (k - 1) (by omega) eq.symm
  · exact second (n - k + (cut - 1)) (by omega) (by omega) (h.2 _ (by omega))

private lemma no_long_overlap {β : Type v} {n L cut : ℕ} {f g : ℕ → β}
    (hL : L < n)
    (first : ∀ i < cut, g i ≠ f (n - L - 1))
    (second : ∀ i, cut ≤ i → i < n → g i ≠ f (n - 1)) :
    ∀ k, Overlap n f g k → k ≤ L := by
  intro k h
  by_contra! hlt
  have hkn := h.1
  by_cases hc : k ≤ cut
  · have eq := h.2 (k - L - 1) (by omega)
    rw [show n - k + (k - L - 1) = n - L - 1 by omega] at eq
    exact first (k - L - 1) (by omega) eq.symm
  · have eq := h.2 (k - 1) (by omega)
    rw [show n - k + (k - 1) = n - 1 by omega] at eq
    exact second (k - 1) (by omega) (by omega) eq.symm

private lemma compare_cross {α : Type u} {n L : ℕ} {x y : ℕ → α} {X Y code : ℕ → ℕ}
    (old : Overlap n x y L) (new : Overlap n X Y L)
    (oldMax : ∀ k, Overlap n x y k → k ≤ L)
    (newMax : ∀ k, Overlap n X Y k → k ≤ L)
    (agree : ∀ i < L, Y i = code i)
    (recode : ∀ k, Overlap L code code k ↔ Overlap L y y k) :
    ∀ k, Overlap n X Y k ↔ Overlap n x y k := by
  intro k
  by_cases h : k ≤ L
  · exact (overlap_iff_border new h).trans
      ((border_congr agree).trans ((recode k).trans (overlap_iff_border old h).symm))
  · exact iff_of_false (fun p => h (newMax _ p)) (fun p => h (oldMax _ p))

private def stitch (cut head pad : ℕ) (first second : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < cut then if i < head then first i else pad else second (i - cut)

private lemma stitch_first {cut head pad i : ℕ} {f g : ℕ → ℕ}
    (hc : i < cut) (hh : i < head) : stitch cut head pad f g i = f i := by simp [stitch, hc, hh]

private lemma stitch_second {cut head pad i : ℕ} {f g : ℕ → ℕ}
    (hc : cut ≤ i) : stitch cut head pad f g i = g (i - cut) := by
  simp [stitch, Nat.not_lt.mpr hc]

private lemma stitch_before {cut head pad forbidden : ℕ} {f g : ℕ → ℕ}
    (hp : pad ≠ forbidden) (hf : ∀ i, f i ≠ forbidden) :
    ∀ i < cut, stitch cut head pad f g i ≠ forbidden := by
  intro i hi
  simp only [stitch, hi, if_true]
  split_ifs
  · exact hf i
  · exact hp

private lemma stitch_boundary {cut head mark : ℕ} {f g : ℕ → ℕ}
    (hc : 0 < cut) (hh : head ≤ cut) (hf : f (head - 1) = mark) :
    stitch cut head mark f g (cut - 1) = mark := by
  by_cases he : head = cut
  · subst head
    simpa [stitch, show cut - 1 < cut by omega] using hf
  · simp [stitch, show cut - 1 < cut by omega, show ¬ cut - 1 < head by omega]

private lemma glued_overlap {n L head pad : ℕ} {x t s : ℕ → ℕ}
    (hL : L ≤ n) (agree : ∀ i < L, x i = s i) :
    Overlap n (stitch (n - L) head pad t s) x L := by
  refine ⟨hL, fun j hj => ?_⟩
  rw [stitch_second (by omega), show n - L + j - (n - L) = j by omega]
  exact (agree j hj).symm

private lemma stitch_bound {cut head pad bound : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i, f i < bound) (hg : ∀ i, g i < bound) (hp : pad < bound) :
    ∀ i, stitch cut head pad f g i < bound := by
  intro i
  unfold stitch
  split_ifs
  · exact hf _
  · exact hp
  · exact hg _

private lemma realize_both {α : Type u} (binary : BinaryRecode α)
    {n L R : ℕ} {x y : ℕ → α}
    (hx : Unbordered n x) (hy : Unbordered n y)
    (hLpos : 0 < L) (hRpos : 0 < R) (hLlt : L < n) (hRlt : R < n)
    (hL : Overlap n x y L) (hR : Overlap n y x R)
    (maxL : ∀ k, Overlap n x y k → k ≤ L)
    (maxR : ∀ k, Overlap n y x k → k ≤ R) :
    ∃ X Y : ℕ → ℕ, (∀ i, X i < 3 ∧ Y i < 3) ∧ SameProfile n x y X Y := by
  have hsum := opposite_overlap_sum_le hx hLlt hRlt hL hR
  obtain ⟨s, sVals, sLast, sPer⟩ := border_recode binary L 0 2 (by decide) y
  obtain ⟨t, tVals, tLast, tPer⟩ := border_recode binary R 0 1 (by decide) x
  let X := stitch (n - L) R 1 t s
  let Y := stitch (n - R) L 2 s t
  have sAvoid (i : ℕ) : s i ≠ 1 := by rcases sVals i with h | h <;> omega
  have tAvoid (i : ℕ) : t i ≠ 2 := by rcases tVals i with h | h <;> omega
  have XFirst : ∀ i < n - L, X i ≠ 2 := stitch_before (by decide) tAvoid
  have YFirst : ∀ i < n - R, Y i ≠ 1 := stitch_before (by decide) sAvoid
  have XSecond : ∀ i, n - L ≤ i → X i ≠ 1 := by
    intro i hi
    rw [show X i = s (i - (n - L)) from stitch_second hi]
    exact sAvoid _
  have YSecond : ∀ i, n - R ≤ i → Y i ≠ 2 := by
    intro i hi
    rw [show Y i = t (i - (n - R)) from stitch_second hi]
    exact tAvoid _
  have XMiddle : X (n - L - 1) = 1 := stitch_boundary (by omega) (by omega) tLast
  have YMiddle : Y (n - R - 1) = 2 := stitch_boundary (by omega) (by omega) sLast
  have XLast : X (n - 1) = 2 := by
    rw [show X (n - 1) = s (n - 1 - (n - L)) from stitch_second (by omega)]
    rwa [show n - 1 - (n - L) = L - 1 by omega]
  have YLast : Y (n - 1) = 1 := by
    rw [show Y (n - 1) = t (n - 1 - (n - R)) from stitch_second (by omega)]
    rwa [show n - 1 - (n - R) = R - 1 by omega]
  have hX : Unbordered n X := unbordered_of_markers (cut := n - L) (by omega)
    (by simpa only [XLast] using XFirst) (by simpa only [XMiddle] using fun i h _ => XSecond i h)
  have hY : Unbordered n Y := unbordered_of_markers (cut := n - R) (by omega)
    (by simpa only [YLast] using YFirst) (by simpa only [YMiddle] using fun i h _ => YSecond i h)
  have forward : ∀ k, Overlap n X Y k → k ≤ L :=
    no_long_overlap (cut := n - R) hLlt
      (by simpa only [XMiddle] using YFirst) (by simpa only [XLast] using fun i h _ => YSecond i h)
  have backward : ∀ k, Overlap n Y X k → k ≤ R :=
    no_long_overlap (cut := n - L) hRlt
      (by simpa only [YMiddle] using XFirst) (by simpa only [YLast] using fun i h _ => XSecond i h)
  have headY : ∀ i < L, Y i = s i := fun i hi => stitch_first (by omega) hi
  have headX : ∀ i < R, X i = t i := fun i hi => stitch_first (by omega) hi
  have xy := compare_cross hL (glued_overlap hLlt.le headY) maxL forward headY sPer
  have yx := compare_cross hR (glued_overlap hRlt.le headX) maxR backward headX tPer
  have sBound (i : ℕ) : s i < 3 := by rcases sVals i with h | h <;> omega
  have tBound (i : ℕ) : t i < 3 := by rcases tVals i with h | h <;> omega
  have xBound : ∀ i, X i < 3 := stitch_bound tBound sBound (by decide)
  have yBound : ∀ i, Y i < 3 := stitch_bound sBound tBound (by decide)
  exact ⟨X, Y, fun i => ⟨xBound i, yBound i⟩,
    fun k => ⟨same_self hx hX, xy k, yx k, same_self hy hY⟩⟩

private lemma realize_one {α : Type u} (binary : BinaryRecode α)
    {n L : ℕ} {x y : ℕ → α} (hx : Unbordered n x) (hy : Unbordered n y)
    (hLpos : 0 < L) (hLlt : L < n) (hL : Overlap n x y L)
    (maxL : ∀ k, Overlap n x y k → k ≤ L)
    (noReverse : ∀ k, Overlap n y x k → k = 0) :
    ∃ X Y : ℕ → ℕ, (∀ i, X i < 4 ∧ Y i < 4) ∧ SameProfile n x y X Y := by
  obtain ⟨s, vals, last, per⟩ := border_recode binary L 1 2 (by decide) y
  let X := stitch (n - L) 0 0 s s
  let Y (i : ℕ) := if i < L then s i else 3
  have leftX : ∀ i < n - L, X i = 0 := fun i hi => by simp [X, stitch, hi]
  have rightX : ∀ i, n - L ≤ i → 0 < X i ∧ X i < 3 := by
    intro i hi
    rw [show X i = s (i - (n - L)) from stitch_second hi]
    rcases vals (i - (n - L)) with h | h <;> omega
  have leftY : ∀ i < L, Y i = s i := fun i hi => by simp [Y, hi]
  have rightY : ∀ i, L ≤ i → Y i = 3 := fun i hi => by simp [Y, Nat.not_lt.mpr hi]
  have XMiddle : X (n - L - 1) = 0 := leftX _ (by omega)
  have YMiddle : Y (L - 1) = 2 := (leftY _ (by omega)).trans last
  have YLast : Y (n - 1) = 3 := rightY _ (by omega)
  have XLast : X (n - 1) = 2 := by
    rw [show X (n - 1) = s (n - 1 - (n - L)) from stitch_second (by omega)]
    rwa [show n - 1 - (n - L) = L - 1 by omega]
  have hX : Unbordered n X := by
    apply unbordered_of_markers (cut := n - L) (by omega)
    · intro i hi; rw [leftX i hi, XLast]; decide
    · intro i hi _; rw [XMiddle]; exact (rightX i hi).1.ne'
  have hY : Unbordered n Y := by
    apply unbordered_of_markers (cut := L) hLpos
    · intro i hi; rw [leftY i hi, YLast]; rcases vals i with h | h <;> omega
    · intro i hi _; rw [rightY i hi, YMiddle]; decide
  have xBound (i : ℕ) : X i < 3 := by
    by_cases hi : i < n - L
    · rw [leftX i hi]; decide
    · exact (rightX i (by omega)).2
  have yBoth (i : ℕ) : Y i ≠ 0 ∧ Y i < 4 := by
    by_cases hi : i < L
    · rw [leftY i hi]; rcases vals i with h | h <;> omega
    · rw [rightY i (by omega)]; decide
  have forward : ∀ k, Overlap n X Y k → k ≤ L := by
    apply no_long_overlap (cut := n) hLlt
    · intro i _; rw [XMiddle]; exact (yBoth i).1
    · intro i hi hn; omega
  have backward (k : ℕ) (h : Overlap n Y X k) : k = 0 := by
    by_contra! nz
    have e := h.2 (k - 1) (by omega)
    rw [show n - k + (k - 1) = n - 1 by have := h.1; omega, YLast] at e
    have := xBound (k - 1)
    omega
  have xy := compare_cross hL (glued_overlap hLlt.le leftY) maxL forward leftY per
  refine ⟨X, Y, fun i => ⟨(xBound i).trans (by decide), (yBoth i).2⟩, fun k => ?_⟩
  refine ⟨same_self hx hX, xy k, ?_, same_self hy hY⟩
  by_cases hz : k = 0
  · subst k; simp [Overlap]
  · exact iff_of_false (fun h => hz (backward _ h)) (fun h => hz (noReverse _ h))

/-- Opposite nonzero cross-overlaps of two unbordered words need at most three
letters. For a cross-overlap in only one direction, four letters suffice. -/
theorem realize_unbordered {α : Type u} (binary : BinaryRecode α)
    {n : ℕ} {x y : ℕ → α} (hx : Unbordered n x) (hy : Unbordered n y)
    (distinct : ∃ i < n, x i ≠ y i)
    (cross : (∃ k > 0, Overlap n x y k) ∨ (∃ k > 0, Overlap n y x k)) :
    ∃ X Y : ℕ → ℕ,
      (∀ i, X i < 4 ∧ Y i < 4) ∧ SameProfile n x y X Y ∧
      (((∃ k > 0, Overlap n x y k) ∧ (∃ k > 0, Overlap n y x k)) →
        ∀ i, X i < 3 ∧ Y i < 3) := by
  obtain ⟨L, hL, maxL⟩ := longest_overlap n x y
  obtain ⟨R, hR, maxR⟩ := longest_overlap n y x
  obtain ⟨j, hj, different⟩ := distinct
  have hLlt : L < n := lt_of_le_of_ne hL.1 (fun e => different (by simpa [e] using hL.2 j (e ▸ hj)))
  have hRlt : R < n := lt_of_le_of_ne hR.1 (fun e => different (by simpa [e] using (hR.2 j (e ▸ hj)).symm))
  by_cases hpL : 0 < L
  · by_cases hpR : 0 < R
    · obtain ⟨X, Y, three, profiles⟩ := realize_both binary hx hy hpL hpR hLlt hRlt hL hR maxL maxR
      exact ⟨X, Y, fun i => ⟨(three i).1.trans (by decide), (three i).2.trans (by decide)⟩,
        profiles, fun _ => three⟩
    · obtain ⟨X, Y, four, profiles⟩ := realize_one binary hx hy hpL hLlt hL maxL
        (fun k hk => by have := maxR k hk; omega)
      refine ⟨X, Y, four, profiles, ?_⟩
      rintro ⟨_, k, hk, ek⟩
      have := maxR k ek
      omega
  · have hpR : 0 < R := by
      rcases cross with ⟨k, hk, ek⟩ | ⟨k, hk, ek⟩
      · have := maxL k ek; omega
      · exact hk.trans_le (maxR k ek)
    obtain ⟨X, Y, four, profiles⟩ := realize_one binary hy hx hpR hRlt hR maxR
      (fun k hk => by have := maxL k hk; omega)
    refine ⟨Y, X, fun i => (four i).symm, fun k => ?_, ?_⟩
    · exact ⟨(profiles k).2.2.2, (profiles k).2.2.1, (profiles k).2.1, (profiles k).1⟩
    · rintro ⟨⟨k, hk, ek⟩, _⟩
      have := maxL k ek
      omega


end UnborderedCorrelation

-- Step oeis-a152139.R1.H1: the binary realization theorem of Guibas and Odlyzko. Every word of
-- length n over any alphabet has a binary word of length n with exactly the same periods.
-- Proof (by strong induction on n, along Halava–Harju–Ilie): let p be the least positive period
-- of w and z the suffix after p (the longest border). The periods of w are 0 together with
-- p + (periods of z), so it suffices to build a binary word with period p, suffix z' (a binary
-- realization of z) and no period below p:
--  * p = n: take 0^(n-1) 1;
--  * 2p ≤ n: take z'[0, p) z'; a smaller period would give, by Fine–Wilf, a period of w dividing p;
--  * 2p > n: take z' c^d z' with d = 2p - n, where one of c = 0, 1 always works. A small period
--    of z' c^d z' makes z' constant or puts c at the last d residues modulo a divisor g > d of p;
--    both letters cannot be forced, by a Chinese remainder argument or by Fine–Wilf on z'.
-- Fine–Wilf is Mathlib's `List.HasPeriod.gcd`.
-- Credit: @58trgrgy2s-oss
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a152139.R1.H1.lean
-- The already accepted proof of binary realization is reproduced in this module.

namespace OMA.P_oeis_a152139_R1_H1

variable {α : Type*}

/-- `i` is a period of the length-`n` prefix of `f`. -/
def Per (f : ℕ → α) (n i : ℕ) : Prop := ∀ k, k + i < n → f k = f (k + i)

lemma per_zero (f : ℕ → α) (n : ℕ) : Per f n 0 := fun k _ => by simp

lemma per_of_le (f : ℕ → α) {n i : ℕ} (h : n ≤ i) : Per f n i := fun k hk => by omega

lemma per_congr {β : Type*} {f g : ℕ → β} {n i : ℕ} (h : ∀ k < n, f k = g k) :
    Per f n i ↔ Per g n i := by
  constructor
  · intro hp k hk
    rw [← h k (by omega), ← h (k + i) hk]
    exact hp k hk
  · intro hp k hk
    rw [h k (by omega), h (k + i) hk]
    exact hp k hk

lemma per_mono {f : ℕ → α} {n m q : ℕ} (hm : m ≤ n) (hp : Per f n q) : Per f m q :=
  fun k hk => hp k (by omega)

lemma per_shift {f : ℕ → α} {n q : ℕ} (a : ℕ) (hp : Per f n q) :
    Per (fun k => f (k + a)) (n - a) q := by
  intro k hk
  show f (k + a) = f (k + q + a)
  rw [show k + q + a = (k + a) + q by ring]
  exact hp _ (by omega)

lemma per_mod {f : ℕ → α} {n q : ℕ} (hq : 0 < q) (hp : Per f n q) :
    ∀ k < n, f k = f (k % q) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkq : k < q
    · rw [Nat.mod_eq_of_lt hkq]
    · have h1 := hp (k - q) (by omega)
      rw [show k - q + q = k by omega] at h1
      have e : (k - q) % q = k % q := by
        have := Nat.add_mod_right (k - q) q
        rw [Nat.sub_add_cancel (by omega : q ≤ k)] at this
        exact this.symm
      rw [← h1, ih (k - q) (by omega) (by omega), e]

lemma per_of_mod {f : ℕ → α} {n q : ℕ} (h : ∀ k < n, f k = f (k % q)) : Per f n q := by
  intro k hk
  rw [h k (by omega), h (k + q) hk, Nat.add_mod_right]

lemma per_iff_list (f : ℕ → α) (n q : ℕ) :
    Per f n q ↔ List.HasPeriod (List.ofFn (fun i : Fin n => f i)) q := by
  rw [List.hasPeriod_iff_getElem?]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  constructor
  · intro h i hi
    rw [dif_pos (by omega), dif_pos (by omega)]
    simp [h i (by omega)]
  · intro h k hk
    have := h k (by omega)
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this

/-- The Fine–Wilf periodicity lemma, from Mathlib's list version. -/
lemma fine_wilf {f : ℕ → α} {n p q : ℕ} (hp : Per f n p) (hq : Per f n q)
    (hlen : p + q - p.gcd q ≤ n) : Per f n (p.gcd q) := by
  rw [per_iff_list] at hp hq ⊢
  exact List.HasPeriod.gcd hp hq (by simpa using hlen)

/-- Periods at least `p` of a word with period `p` are those of its suffix after `p`, shifted. -/
lemma border {f : ℕ → α} {n p i : ℕ} (hp : Per f n p) (hpi : p ≤ i) :
    Per f n i ↔ Per (fun k => f (k + p)) (n - p) (i - p) := by
  constructor
  · intro hi k hk
    show f (k + p) = f (k + (i - p) + p)
    rw [show k + (i - p) + p = k + i by omega, ← hp k (by omega)]
    exact hi k (by omega)
  · intro hz k hk
    have h1 : f (k + p) = f (k + (i - p) + p) := hz k (by omega)
    rw [show k + (i - p) + p = k + i by omega] at h1
    rw [hp k (by omega), h1]

lemma mod_sub {g s j : ℕ} (hj1 : 1 ≤ j) (hjg : j ≤ g) (hs : 0 < s) :
    (g * s - j) % g = g - j := by
  have hm : g * s = g * (s - 1) + g := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e : g * s - j = (g - j) + g * (s - 1) := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

section filler

/-- The word `u c^d u`, with `|u| = ℓ`. -/
def Y (u : ℕ → Bool) (ℓ d : ℕ) (c : Bool) : ℕ → Bool := fun k =>
  if k < ℓ then u k else if k < ℓ + d then c else u (k - (ℓ + d))

variable {u : ℕ → Bool} {ℓ d : ℕ}

lemma Y_lt {c : Bool} {k : ℕ} (hk : k < ℓ) : Y u ℓ d c k = u k := by
  simp [Y, hk]

lemma Y_mid {c : Bool} {k : ℕ} (h1 : ℓ ≤ k) (h2 : k < ℓ + d) : Y u ℓ d c k = c := by
  simp [Y, h2, not_lt.2 h1]

lemma Y_hi {c : Bool} {k : ℕ} (h : ℓ + d ≤ k) : Y u ℓ d c k = u (k - (ℓ + d)) := by
  unfold Y
  rw [if_neg (by omega), if_neg (by omega)]

lemma Y_per (c : Bool) : Per (Y u ℓ d c) (2 * ℓ + d) (ℓ + d) := by
  intro k hk
  rw [Y_lt (by omega), Y_hi (by omega)]
  congr 1; omega

/-- A period at most `d` spreads the filler letter over all of `u`. -/
lemma run_case {c : Bool} {q : ℕ} (hq0 : 0 < q) (hqd : q ≤ d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : ∀ k < ℓ, u k = c := by
  have key : ∀ m k, ℓ + d - k = m → k < ℓ + d → Y u ℓ d c k = c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hm hk
      by_cases hkl : ℓ ≤ k
      · exact Y_mid hkl hk
      · rw [hper k (by omega)]
        exact ih (ℓ + d - (k + q)) (by omega) (k + q) rfl (by omega)
  intro k hk
  rw [← Y_lt (u := u) (d := d) (c := c) hk]
  exact key _ k rfl (by omega)

/-- A period strictly between `ℓ` and `ℓ + d` also makes `u` constant. -/
lemma big_case {c : Bool} {q : ℕ} (hlq : ℓ < q) (hq : q < ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : ∀ k < ℓ, u k = c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [← Y_lt (u := u) (d := d) (c := c) hk, hper k (by omega)]
    by_cases h : k + q < ℓ + d
    · exact Y_mid (by omega) h
    · rw [Y_hi (by omega)]
      exact ih _ (by omega) (by omega)

/-- A period `g > d` dividing `ℓ + d` puts the filler letter at the last `d` residues mod `g`. -/
lemma struct_case {c : Bool} {g : ℕ} (hdg : d < g) (hdvd : g ∣ ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) g) : ∀ k < ℓ, g - d ≤ k % g → u k = c := by
  intro k hk hr
  have hg0 : 0 < g := by omega
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  have hm : g * (t - 1) + g = ℓ + d := by
    rw [← Nat.mul_succ, show (t - 1).succ = t by omega]; exact ht.symm
  have hkg : k % g < g := Nat.mod_lt _ hg0
  have hyk : Y u ℓ d c k = Y u ℓ d c (k % g) := per_mod hg0 hper k (by omega)
  have hyj : Y u ℓ d c (k % g + g * (t - 1)) =
      Y u ℓ d c ((k % g + g * (t - 1)) % g) := per_mod hg0 hper _ (by omega)
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod] at hyj
  rw [← Y_lt (u := u) (d := d) (c := c) hk, hyk, ← hyj, Y_mid (by omega) (by omega)]

/-- What a small period of `u c^d u` forces on `u`. -/
def S (u : ℕ → Bool) (ℓ d : ℕ) (c : Bool) : Prop :=
  (∀ k < ℓ, u k = c) ∨
    ∃ g, d < g ∧ g ≤ ℓ ∧ g ∣ ℓ + d ∧ Per u ℓ g ∧ ∀ k < ℓ, g - d ≤ k % g → u k = c

lemma S_of_per {c : Bool} {q : ℕ} (hq0 : 0 < q) (hq : q < ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : S u ℓ d c := by
  by_cases h1 : q ≤ d
  · exact Or.inl (run_case hq0 h1 hper)
  by_cases h2 : ℓ < q
  · exact Or.inl (big_case h2 hq hper)
  push Not at h1 h2
  have hfw := fine_wilf hper (Y_per c) (by omega)
  have hg0 : 0 < q.gcd (ℓ + d) := Nat.gcd_pos_of_pos_left _ hq0
  have hgq : q.gcd (ℓ + d) ≤ q := Nat.gcd_le_left _ hq0
  have hgd : q.gcd (ℓ + d) ∣ ℓ + d := Nat.gcd_dvd_right _ _
  by_cases h3 : q.gcd (ℓ + d) ≤ d
  · exact Or.inl (run_case hg0 h3 hfw)
  push Not at h3
  refine Or.inr ⟨q.gcd (ℓ + d), h3, by omega, hgd, ?_, struct_case h3 hgd hfw⟩
  have hp' : Per (Y u ℓ d c) ℓ (q.gcd (ℓ + d)) := per_mono (by omega) hfw
  exact (per_congr (fun k hk => Y_lt hk)).1 hp'

lemma both_struct (hd : 0 < d) {g0 g1 : ℕ} (hd0 : d < g0) (hl0 : g0 ≤ ℓ)
    (hdv0 : g0 ∣ ℓ + d) (hp0 : Per u ℓ g0) (hc0 : ∀ k < ℓ, g0 - d ≤ k % g0 → u k = false)
    (hd1 : d < g1) (hl1 : g1 ≤ ℓ) (hdv1 : g1 ∣ ℓ + d) (hp1 : Per u ℓ g1)
    (hc1 : ∀ k < ℓ, g1 - d ≤ k % g1 → u k = true) : False := by
  have hL : Nat.lcm g0 g1 ∣ ℓ + d := Nat.lcm_dvd hdv0 hdv1
  have hLpos : 0 < Nat.lcm g0 g1 := Nat.lcm_pos (by omega) (by omega)
  have hLle : Nat.lcm g0 g1 ≤ ℓ + d := Nat.le_of_dvd (by omega) hL
  -- residues just below a common multiple
  have last0 : ∀ s, 0 < s → (g0 * s - 1) % g0 = g0 - 1 := fun s hs => mod_sub le_rfl (by omega) hs
  have last1 : ∀ s, 0 < s → (g1 * s - 1) % g1 = g1 - 1 := fun s hs => mod_sub le_rfl (by omega) hs
  rcases Nat.lt_or_ge (Nat.lcm g0 g1) (ℓ + d) with hlt | hge
  · -- the common multiple `lcm - 1` lies inside `u`
    obtain ⟨t, ht⟩ := hL
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t <;> simp_all
      · exact h
    have h2L : 2 * Nat.lcm g0 g1 ≤ ℓ + d := by
      rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ ht2
    obtain ⟨s0, hs0⟩ := Nat.dvd_lcm_left g0 g1
    obtain ⟨s1, hs1⟩ := Nat.dvd_lcm_right g0 g1
    have hs0p : 0 < s0 := by
      rcases Nat.eq_zero_or_pos s0 with h | h
      · rw [h, mul_zero] at hs0; omega
      · exact h
    have hs1p : 0 < s1 := by
      rcases Nat.eq_zero_or_pos s1 with h | h
      · rw [h, mul_zero] at hs1; omega
      · exact h
    have hk : Nat.lcm g0 g1 - 1 < ℓ := by omega
    have a := hc0 _ hk (by rw [hs0, last0 s0 hs0p]; omega)
    have b := hc1 _ hk (by rw [hs1, last1 s1 hs1p]; omega)
    rw [a] at b; exact Bool.false_ne_true b
  · have hLeq : Nat.lcm g0 g1 = ℓ + d := le_antisymm hLle hge
    have hh0 : 0 < Nat.gcd g0 g1 := Nat.gcd_pos_of_pos_left _ (by omega)
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left g0 g1
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right g0 g1
    have hgl := Nat.gcd_mul_lcm g0 g1
    rw [hLeq] at hgl
    have hpab : ℓ + d = Nat.gcd g0 g1 * (a * b) := by
      apply Nat.eq_of_mul_eq_mul_left hh0
      rw [hgl]
      calc g0 * g1 = (Nat.gcd g0 g1 * a) * (Nat.gcd g0 g1 * b) := by rw [← ha, ← hb]
        _ = Nat.gcd g0 g1 * (Nat.gcd g0 g1 * (a * b)) := by ring
    obtain ⟨s0, hs0⟩ := hdv0
    obtain ⟨s1, hs1⟩ := hdv1
    have hs0p : 0 < s0 := by
      rcases Nat.eq_zero_or_pos s0 with h | h
      · rw [h, mul_zero] at hs0; omega
      · exact h
    have hs1p : 0 < s1 := by
      rcases Nat.eq_zero_or_pos s1 with h | h
      · rw [h, mul_zero] at hs1; omega
      · exact h
    -- residues near the end of the common period
    have end0 : ∀ j, 1 ≤ j → j ≤ d → (ℓ + d - j) % g0 = g0 - j := by
      intro j hj1 hjd; rw [hs0]; exact mod_sub hj1 (by omega) hs0p
    have end1 : ∀ j, 1 ≤ j → j ≤ d → (ℓ + d - j) % g1 = g1 - j := by
      intro j hj1 hjd; rw [hs1]; exact mod_sub hj1 (by omega) hs1p
    generalize hH : Nat.gcd g0 g1 = H at ha hb hgl hh0 hpab
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · rw [mul_zero] at ha; omega
        · rw [mul_one] at ha
          rw [one_mul, ← hb] at hpab; omega
      · exact h
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b
        · rw [mul_zero] at hb; omega
        · rw [mul_one] at hb
          rw [mul_one, ← ha] at hpab; omega
      · exact h
    have hg0m : (g0 - 1) % H = H - 1 := by rw [ha]; exact mod_sub le_rfl (by omega) (by omega)
    have hg1m : (g1 - 1) % H = H - 1 := by rw [hb]; exact mod_sub le_rfl (by omega) (by omega)
    have x0 := hc0 (g0 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have x1 := hc1 (g1 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rcases Nat.lt_or_ge H d with hhd | hhd
    · -- Chinese remainder: a point that is `-1` mod `g0` and `-1 - H` mod `g1`
      have hcompat : g0 - 1 ≡ g1 - 1 - H [MOD Nat.gcd g0 g1] := by
        rw [hH]
        unfold Nat.ModEq
        rw [hg0m]
        have e : g1 - 1 - H = H * (b - 1) - 1 := by
          rw [Nat.mul_sub_one, ← hb]; omega
        rw [e, mod_sub le_rfl (by omega) (by omega)]
      have hk_lt := Nat.chineseRemainder'_lt_lcm hcompat (by omega) (by omega)
      have hk0 := (Nat.chineseRemainder' hcompat).prop.1
      have hk1 := (Nat.chineseRemainder' hcompat).prop.2
      generalize (Nat.chineseRemainder' hcompat : ℕ) = K at hk_lt hk0 hk1
      rw [hLeq] at hk_lt
      unfold Nat.ModEq at hk0 hk1
      rw [Nat.mod_eq_of_lt (by omega : g0 - 1 < g0)] at hk0
      rw [Nat.mod_eq_of_lt (by omega : g1 - 1 - H < g1)] at hk1
      by_cases hKl : K < ℓ
      · have y0 := hc0 K hKl (by omega)
        have y1 := hc1 K hKl (by omega)
        rw [y0] at y1; exact Bool.false_ne_true y1
      · have e0 := end0 (ℓ + d - K) (by omega) (by omega)
        have e1 := end1 (ℓ + d - K) (by omega) (by omega)
        rw [show ℓ + d - (ℓ + d - K) = K by omega] at e0 e1
        omega
    · -- Fine–Wilf on `u` gives the common period `H`
      have hlen : g0 + g1 - Nat.gcd g0 g1 ≤ ℓ := by
        have hab : a + b ≤ a * b := by nlinarith
        have := Nat.mul_le_mul_left H hab
        rw [mul_add] at this
        rw [hH]
        omega
      have hfw := fine_wilf hp0 hp1 hlen
      rw [hH] at hfw
      have e0 := per_mod hh0 hfw (g0 - 1) (by omega)
      have e1 := per_mod hh0 hfw (g1 - 1) (by omega)
      rw [hg0m, x0] at e0
      rw [hg1m, x1] at e1
      rw [← e0] at e1; exact Bool.false_ne_true e1.symm

lemma not_both (hℓ : 0 < ℓ) (hd : 0 < d) : ¬ (S u ℓ d false ∧ S u ℓ d true) := by
  rintro ⟨h0, h1⟩
  rcases h0 with h0 | ⟨g0, hd0, hl0, hdv0, hp0, hc0⟩ <;>
    rcases h1 with h1 | ⟨g1, hd1, hl1, hdv1, hp1, hc1⟩
  · have := (h0 0 hℓ).symm.trans (h1 0 hℓ); simp at this
  · have a := h0 (g1 - 1) (by omega)
    have b := hc1 (g1 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [a] at b; simp at b
  · have a := h1 (g0 - 1) (by omega)
    have b := hc0 (g0 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [a] at b; simp at b
  · exact both_struct hd hd0 hl0 hdv0 hp0 hc0 hd1 hl1 hdv1 hp1 hc1

/-- One of `u 0^d u` and `u 1^d u` has no period below `ℓ + d`. -/
lemma filler (u : ℕ → Bool) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∃ c : Bool, ∀ q, 0 < q → q < ℓ + d → ¬ Per (Y u ℓ d c) (2 * ℓ + d) q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q0, h00, h01, h02⟩ := hcon false
  obtain ⟨q1, h10, h11, h12⟩ := hcon true
  exact not_both hℓ hd ⟨S_of_per h00 h01 h02, S_of_per h10 h11 h12⟩

end filler

/-- Every word has a binary word of the same length with exactly the same periods. -/
theorem realize : ∀ (n : ℕ) (f : ℕ → α), ∃ g : ℕ → Bool, ∀ i, Per g n i ↔ Per f n i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => false, fun i =>
      ⟨fun _ => per_of_le f (Nat.zero_le _), fun _ => per_of_le _ (Nat.zero_le _)⟩⟩
  classical
  have hex : ∃ p, 0 < p ∧ Per f n p := ⟨n, hn, per_of_le f le_rfl⟩
  obtain ⟨hp0, hpf⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < Nat.find hex → ¬ Per f n i :=
    fun i hi hip h => Nat.find_min hex hip ⟨hi, h⟩
  have hpn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, per_of_le f le_rfl⟩
  generalize Nat.find hex = p at hp0 hpf hmin hpn
  -- a binary word with period `p`, the right suffix and no smaller period does the job
  have key : ∀ g : ℕ → Bool, Per g n p →
      (∀ i, Per (fun k => g (k + p)) (n - p) i ↔ Per (fun k => f (k + p)) (n - p) i) →
      (∀ i, 0 < i → i < p → ¬ Per g n i) → ∀ i, Per g n i ↔ Per f n i := by
    intro g hgp hz hsmall i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨fun _ => per_zero f n, fun _ => per_zero g n⟩
    by_cases hip : i < p
    · exact ⟨fun h => absurd h (hsmall i hi hip), fun h => absurd h (hmin i hi hip)⟩
    · push Not at hip
      rw [border hgp hip, border hpf hip, hz]
  obtain ⟨z', hz'⟩ := ih (n - p) (by omega) (fun k => f (k + p))
  by_cases hpe : p = n
  · -- no proper period: `0^(n-1) 1`
    refine ⟨fun k => decide (k = n - 1), key _ (per_of_le _ (by omega)) ?_ ?_⟩
    · intro i
      exact ⟨fun _ => per_of_le _ (by omega), fun _ => per_of_le _ (by omega)⟩
    · intro i hi hip h
      have := h (n - 1 - i) (by omega)
      simp [show n - 1 - i + i = n - 1 by omega] at this
      omega
  by_cases h2 : 2 * p ≤ n
  · -- long word: prefix the first `p` letters of the suffix's realization
    have hz'p : Per z' (n - p) p := (hz' p).2 (per_shift p hpf)
    have hshift : (fun k => (fun k => if k < p then z' k else z' (k - p)) (k + p)) = z' := by
      funext k
      simp only
      rw [if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨fun k => if k < p then z' k else z' (k - p), key _ ?_ ?_ ?_⟩
    · intro k hk
      simp only
      rw [if_neg (show ¬ (k + p < p) by omega)]
      by_cases hkp : k < p
      · rw [if_pos hkp, Nat.add_sub_cancel]
      · rw [if_neg hkp, show k + p - p = k - p + p by omega]
        exact hz'p (k - p) (by omega)
    · intro i
      rw [hshift]
      exact hz' i
    · intro i hi hip hg
      have hgp : Per (fun k => if k < p then z' k else z' (k - p)) n p := by
        intro k hk
        simp only
        rw [if_neg (show ¬ (k + p < p) by omega)]
        by_cases hkp : k < p
        · rw [if_pos hkp, Nat.add_sub_cancel]
        · rw [if_neg hkp, show k + p - p = k - p + p by omega]
          exact hz'p (k - p) (by omega)
      have hfw := fine_wilf hg hgp (by omega)
      have he0 : 0 < i.gcd p := Nat.gcd_pos_of_pos_left _ hi
      have hep : i.gcd p ∣ p := Nat.gcd_dvd_right i p
      have hei : i.gcd p ≤ i := Nat.gcd_le_left p hi
      have hz_e : Per (fun k => f (k + p)) (n - p) (i.gcd p) := by
        have := per_shift p hfw
        rw [hshift] at this
        exact (hz' _).1 this
      apply hmin (i.gcd p) he0 (by omega)
      apply per_of_mod
      intro k hk
      rw [per_mod hp0 hpf k hk]
      have hkp : k % p < p := Nat.mod_lt _ hp0
      have hke : k % i.gcd p < i.gcd p := Nat.mod_lt _ he0
      have e1 : f (k % p) = f (k % p + p) := hpf (k % p) (by omega)
      have e2 : f (k % p + p) = f (k % p % i.gcd p + p) := per_mod he0 hz_e (k % p) (by omega)
      rw [Nat.mod_mod_of_dvd _ hep] at e2
      have e3 : f (k % i.gcd p) = f (k % i.gcd p + p) := hpf _ (by omega)
      rw [e1, e2, ← e3]
  · -- short word: `z' c^d z'` with the filler letter from `filler`
    have hl : 0 < n - p := by omega
    have hd : 0 < 2 * p - n := by omega
    obtain ⟨c, hc⟩ := filler z' (n - p) (2 * p - n) hl hd
    have hn' : 2 * (n - p) + (2 * p - n) = n := by omega
    have hp' : n - p + (2 * p - n) = p := by omega
    refine ⟨Y z' (n - p) (2 * p - n) c, key _ ?_ ?_ ?_⟩
    · have := Y_per (u := z') (ℓ := n - p) (d := 2 * p - n) c
      rw [hn', hp'] at this
      exact this
    · intro i
      rw [← hz' i]
      apply per_congr
      intro k hk
      show Y z' (n - p) (2 * p - n) c (k + p) = z' k
      rw [Y_hi (by omega)]
      congr 1; omega
    · intro i hi hip
      have := hc i hi (by omega)
      rwa [hn'] at this

end OMA.P_oeis_a152139_R1_H1


namespace UnborderedCorrelation

private lemma self_overlap_period {α : Type*} {n k : ℕ} {f : ℕ → α} (hk : k ≤ n) :
    Overlap n f f k ↔ OMA.P_oeis_a152139_R1_H1.Per f n (n - k) := by
  constructor
  · intro h j hj
    have eq := (h.2 j (by omega)).symm
    simpa [Nat.add_comm] using eq
  · intro h
    refine ⟨hk, fun j hj => ?_⟩
    have eq := (h j (by omega)).symm
    simpa [Nat.add_comm] using eq

theorem binary_recode (α : Type*) : BinaryRecode α := by
  intro n x
  obtain ⟨z, hz⟩ := OMA.P_oeis_a152139_R1_H1.realize n x
  refine ⟨z, fun k => ?_⟩
  by_cases hk : k ≤ n
  · rw [self_overlap_period hk, self_overlap_period hk, hz]
  · exact iff_of_false (fun h => hk h.1) (fun h => hk h.1)


end UnborderedCorrelation

namespace UnborderedCorrelation

open OMA.S_oeis_a152139

private lemma cor_overlap {m q : ℕ} {x y : Fin m → Fin q} {a b : ℕ → Fin q}
    (ha : ∀ i : Fin m, a i.val = x i) (hb : ∀ i : Fin m, b i.val = y i) (i : Fin m) :
    cor x y i = true ↔ Overlap m a b (m - i.val) := by
  rw [cor, decide_eq_true_eq]
  have hi := i.isLt
  constructor
  · intro h
    refine ⟨Nat.sub_le _ _, fun j hj => ?_⟩
    have hjm : j < m := by omega
    have hkj : i.val + j < m := by omega
    have e : m - (m - i.val) + j = i.val + j := by omega
    rw [e]
    simpa only [ha ⟨i.val + j, hkj⟩, hb ⟨j, hjm⟩] using
      h ⟨j, hjm⟩ ⟨i.val + j, hkj⟩ rfl
  · intro h j k hjk
    have hj : j.val < m - i.val := by have := k.isLt; omega
    have e : m - (m - i.val) + j.val = k.val := by omega
    simpa only [e, ha k, hb j] using h.2 j.val hj

private lemma cor_preserved {m q : ℕ}
    {u v : Fin m → Fin q} {s t : ℕ → Fin q}
    (hs : ∀ i : Fin m, s i.val = u i) (ht : ∀ i : Fin m, t i.val = v i)
    {X Y : ℕ → ℕ} (hX : ∀ i, X i < 4) (hY : ∀ i, Y i < 4)
    (same : ∀ k, Overlap m X Y k ↔ Overlap m s t k) :
    cor (fun i => ⟨X i.val, hX i.val⟩) (fun i => ⟨Y i.val, hY i.val⟩) = cor u v := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [cor_overlap (a := fun k => ⟨X k, hX k⟩) (b := fun k => ⟨Y k, hY k⟩)
    (fun _ => rfl) (fun _ => rfl), cor_overlap hs ht]
  refine Iff.trans ?_ (same _)
  exact ⟨fun h => ⟨h.1, fun j hj => congrArg Fin.val (h.2 j hj)⟩,
         fun h => ⟨h.1, fun j hj => Fin.ext (h.2 j hj)⟩⟩

end UnborderedCorrelation

open OMA.S_oeis_a152139 UnborderedCorrelation

theorem OMA.solution : OMA.R_oeis_a152139_R1_H2_R1.H3 := by
  classical
  intro m q hm x y different cross hx hy
  let extend (w : Fin m → Fin q) (i : ℕ) : Fin q :=
    if hi : i < m then w ⟨i, hi⟩ else w ⟨0, hm⟩
  have agrees (w : Fin m → Fin q) (i : Fin m) : extend w i.val = w i := by
    simp [extend, i.isLt]
  have unbordered (w : Fin m → Fin q)
      (hw : ∀ i : Fin m, 0 < i.val → cor w w i = false) :
      Unbordered m (extend w) := by
    intro k hk hkm overlap
    let i : Fin m := ⟨m - k, by omega⟩
    have he : m - i.val = k := by dsimp [i]; omega
    have found := (cor_overlap (agrees w) (agrees w) i).mpr (by rwa [he])
    rw [hw i (by dsimp [i]; omega)] at found
    exact Bool.noConfusion found
  have differs : ∃ j < m, extend x j ≠ extend y j := by
    by_contra! h
    apply different
    funext i
    simpa [agrees] using h i.val i.isLt
  have cross' :
      (∃ k > 0, Overlap m (extend x) (extend y) k) ∨
        (∃ k > 0, Overlap m (extend y) (extend x) k) := by
    obtain ⟨i, hi | hi⟩ := cross
    · exact Or.inl ⟨m - i.val, by omega, (cor_overlap (agrees x) (agrees y) i).mp hi⟩
    · exact Or.inr ⟨m - i.val, by omega, (cor_overlap (agrees y) (agrees x) i).mp hi⟩
  obtain ⟨X, Y, bounds, profiles, _⟩ :=
    realize_unbordered (binary_recode _) (unbordered x hx) (unbordered y hy) differs cross'
  let a : Fin m → Fin 4 := fun i => ⟨X i.val, (bounds i.val).1⟩
  let b : Fin m → Fin 4 := fun i => ⟨Y i.val, (bounds i.val).2⟩
  refine ⟨a, b, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · exact cor_preserved (agrees x) (agrees x) (fun i => (bounds i).1)
      (fun i => (bounds i).1) (fun k => (profiles k).1)
  · exact cor_preserved (agrees x) (agrees y) (fun i => (bounds i).1)
      (fun i => (bounds i).2) (fun k => (profiles k).2.1)
  · exact cor_preserved (agrees y) (agrees x) (fun i => (bounds i).2)
      (fun i => (bounds i).1) (fun k => (profiles k).2.2.1)
  · exact cor_preserved (agrees y) (agrees y) (fun i => (bounds i).2)
      (fun i => (bounds i).2) (fun k => (profiles k).2.2.2)
