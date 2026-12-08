import OMAReductions.R_arxiv_2009_06565_R1

/-!
# Proof of `arxiv-2009.06565.R1.H2`

We prove that for every `n ≥ 1`, the number of tournament score multisets on `n` vertices
satisfies `(1 / 8 : ℝ) * 4 ^ n ≤ ((Set.range (score (n := n))).ncard : ℝ) * n ^ 3`.

The proof consists of four self-contained combinatorial steps:
1. **Central binomial lower bound:** `(2 * m + 1) * (2 * m).choose m ≥ 4 ^ m` since
   `C(2m, m)` is the maximum term in `∑_{k=0}^{2m} C(2m, k) = 4^m`.
2. **Modular equipartition (`EGZ0`):** The set `MonoSeq (n - 1) n` of monotone sequences
   `Fin (n - 1) → Fin n` has cardinality `C(2n - 2, n - 1)`. The cyclic `+1 mod n` shift
   bijection shifts the sum by `-1 mod n`, so all `n` residue classes have equal size
   `C(2n - 2, n - 1) / n`.
3. **Cyclic shift into Landau sequences:** Prepending `0`, shifting by the integer
   `q = (C(n, 2) - ∑ a) / n`, and cyclically rotating to the minimum `r*` of the prefix
   defect `P(r) = ∑_{i < r} (b_i - i)` produces a valid Landau sequence `t` with `(a ↦ (t, r*))`
   injective. Hence `n * |Landau n| ≥ |EGZ0 n|`.
4. **Landau's theorem (sufficiency):** Given a Landau sequence `t`, minimizing
   `∑ |deg_T(i) - t(i)|` over tournaments `T` yields `score T = univ.val.map t`: otherwise,
   from a vertex `u` with `deg_T(u) > t(u)`, either some reachable `w` has `deg_T(w) < t(w)`
   (reversing a shortest `u → w` directed path decreases the objective by 2) or the reachable
   set `R` violates `C(|R|, 2) = ∑_{v ∈ R} deg_T(v) > ∑_{v ∈ R} t(v) ≥ C(|R|, 2)`.
-/

-- Step arxiv-2009.06565.R1.H2
-- Credit: @josephabickel

namespace Arxiv2009H2Proof

noncomputable section

open OMA.S_arxiv_2009_06565 OMA.R_arxiv_2009_06565_R1
open Finset Filter
open scoped BigOperators Classical

/-! ### Section 1: Central binomial lower bound -/

private lemma four_pow_le_choose_mul (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  rw [h4, ← Nat.sum_range_choose]
  calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmid := Nat.choose_le_middle k (2 * m)
        simpa [show (2 * m) / 2 = m by omega] using hmid
    _ = (2 * m + 1) * (2 * m).choose m := by simp

/-! ### Section 2: Monotone sequences and modular equipartition -/

private def MonoSeq (k n : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun a => Monotone a

private lemma strictMono_add_le {k N : ℕ} {g : Fin k → Fin N} (hg : StrictMono g)
    {i j : Fin k} (hij : i ≤ j) : (g i).1 + (j.1 - i.1) ≤ (g j).1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
  rw [show j.1 - i.1 = d by omega]
  induction d generalizing j with
  | zero =>
    have heq : j = i := Fin.ext (by omega)
    subst heq; omega
  | succ d ih =>
    let j' : Fin k := ⟨i.1 + d, by omega⟩
    have hj'i : i ≤ j' := Fin.mk_le_mk.mpr (by omega)
    have hj'j : j' < j := Fin.mk_lt_mk.mpr (by omega)
    have hstep : (g j').1 < (g j).1 := hg hj'j
    have hih := ih (j := j') hj'i rfl
    omega

private lemma strictMono_eq_of_image_eq {k N : ℕ} {f g : Fin k → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hval : ∀ (m : ℕ) (hm : m < k), f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : f ⟨m, hm⟩ ∈ Finset.univ.image g := by
          rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hjl : j < ⟨m, hm⟩ := by
          by_contra hge
          have hle : ⟨m, hm⟩ ≤ j := le_of_not_gt hge
          have : g ⟨m, hm⟩ ≤ g j := hg.monotone hle
          rw [hj] at this
          exact not_lt_of_ge this hlt
        have heq := ih j.1 hjl j.2
        have hj_eq : (⟨j.1, j.2⟩ : Fin k) = j := Fin.ext rfl
        rw [hj_eq] at heq
        have : f j = f ⟨m, hm⟩ := heq.trans hj
        exact ne_of_lt (hf hjl) this
      · have hmem : g ⟨m, hm⟩ ∈ Finset.univ.image f := by
          rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hjl : j < ⟨m, hm⟩ := by
          by_contra hge
          have hle : ⟨m, hm⟩ ≤ j := le_of_not_gt hge
          have : f ⟨m, hm⟩ ≤ f j := hf.monotone hle
          rw [hj] at this
          exact not_lt_of_ge this hgt
        have heq := ih j.1 hjl j.2
        have hj_eq : (⟨j.1, j.2⟩ : Fin k) = j := Fin.ext rfl
        rw [hj_eq] at heq
        have : g j = g ⟨m, hm⟩ := heq.symm.trans hj
        exact ne_of_lt (hg hjl) this
  funext i
  exact hval i.1 i.2

private lemma card_monoSeq (k n : ℕ) (hn : 1 ≤ n) :
    (MonoSeq k n).card = (n + k - 1).choose k := by
  let N := n + k - 1
  have hcard_target : ((Finset.univ : Finset (Fin N)).powersetCard k).card = N.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_target]
  let mkSet (a : Fin k → Fin n) : Finset (Fin N) :=
    Finset.univ.image fun i : Fin k => (⟨(a i).1 + i.1, by omega⟩ : Fin N)
  refine Finset.card_bij (fun a _ => mkSet a) ?_ ?_ ?_
  · intro a ha
    have ha_mono : Monotone a := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hinj : Function.Injective (fun i : Fin k => (⟨(a i).1 + i.1, by omega⟩ : Fin N)) := by
      intro i j hij
      have hval : (a i).1 + i.1 = (a j).1 + j.1 := congrArg Fin.val hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have : (a i).1 ≤ (a j).1 := ha_mono (le_of_lt hlt); omega
      · rfl
      · have : (a j).1 ≤ (a i).1 := ha_mono (le_of_lt hgt); omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb heq
    have ha_mono : Monotone a := (Finset.mem_filter.mp ha).2
    have hb_mono : Monotone b := (Finset.mem_filter.mp hb).2
    have hfa : StrictMono (fun i : Fin k => (⟨(a i).1 + i.1, by omega⟩ : Fin N)) := by
      intro i j hij
      have : (a i).1 ≤ (a j).1 := ha_mono (le_of_lt hij)
      exact Fin.mk_lt_mk.mpr (by omega)
    have hfb : StrictMono (fun i : Fin k => (⟨(b i).1 + i.1, by omega⟩ : Fin N)) := by
      intro i j hij
      have : (b i).1 ≤ (b j).1 := hb_mono (le_of_lt hij)
      exact Fin.mk_lt_mk.mpr (by omega)
    have hfun := strictMono_eq_of_image_eq hfa hfb heq
    funext i
    have hi := congrArg Fin.val (congrFun hfun i)
    dsimp at hi
    exact Fin.ext (by omega)
  · intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e : Fin k ≃o ↥S := S.orderIsoOfFin hScard
    let g : Fin k → Fin N := fun i => (e i).1
    have hg : StrictMono g := fun i j hij => e.strictMono hij
    have hge_i : ∀ i : Fin k, i.1 ≤ (g i).1 := fun i => by
      have hi0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hle := strictMono_add_le hg (i := ⟨0, hi0⟩) (j := i) (Fin.le_def.mpr (Nat.zero_le _))
      dsimp at hle
      omega
    have hlt_n : ∀ i : Fin k, (g i).1 - i.1 < n := fun i => by
      have hi0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hle := strictMono_add_le hg (i := i) (j := ⟨k - 1, by omega⟩)
        (Fin.le_def.mpr (show i.1 ≤ k - 1 by have := i.2; omega))
      have hlast : (g ⟨k - 1, by omega⟩).1 < N := (g ⟨k - 1, by omega⟩).2
      dsimp at hle
      omega
    let a : Fin k → Fin n := fun i => ⟨(g i).1 - i.1, hlt_n i⟩
    have ha_mono : Monotone a := by
      intro i j hij
      have hstep := strictMono_add_le hg hij
      have hi := hge_i i
      exact Fin.mk_le_mk.mpr (by omega)
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mono⟩, ?_⟩
    ext x
    simp only [mkSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hgi : (⟨(a i).1 + i.1, by omega⟩ : Fin N) = g i := by
        apply Fin.ext
        have hi := hge_i i
        dsimp only [a]
        omega
      rw [hgi]
      exact (e i).2
    · intro hx
      let i := e.symm ⟨x, hx⟩
      refine ⟨i, ?_⟩
      apply Fin.ext
      have hgi : g i = x := by
        dsimp only [g, i]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      have hi := hge_i i
      dsimp only [a]
      rw [← hgi]
      omega

private def seqSum {k n : ℕ} (a : Fin k → Fin n) : ℕ :=
  ∑ i : Fin k, (a i).1

private def maxCount {k n : ℕ} (a : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (a i).1 = n - 1).card

private def zeroCount {k n : ℕ} (a : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (a i).1 = 0).card

private lemma card_fin_filter_ge (k c : ℕ) (hc : c ≤ k) :
    (Finset.univ.filter fun i : Fin k => k - c ≤ i.1).card = c := by
  have heq : (Finset.univ.filter fun i : Fin k => k - c ≤ i.1) =
      (Finset.univ : Finset (Fin c)).image (fun j : Fin c => (⟨k - c + j.1, by omega⟩ : Fin k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.1 - (k - c), by have := i.2; omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨j, rfl⟩; dsimp; omega
  rw [heq, Finset.card_image_of_injective _ (fun j1 j2 h => by
    have hv : k - c + j1.1 = k - c + j2.1 := congrArg Fin.val h
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

private lemma card_fin_filter_lt (k c : ℕ) (hc : c ≤ k) :
    (Finset.univ.filter fun i : Fin k => i.1 < c).card = c := by
  have heq : (Finset.univ.filter fun i : Fin k => i.1 < c) =
      (Finset.univ : Finset (Fin c)).image (fun j : Fin c => (⟨j.1, by omega⟩ : Fin k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [heq]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro j1 j2 h; exact Fin.ext (by simpa using congrArg Fin.val h)

private lemma maxCount_iff {k n : ℕ} {a : Fin k → Fin n} (ha : Monotone a) (i : Fin k) :
    (a i).1 = n - 1 ↔ k - maxCount a ≤ i.1 := by
  let S := Finset.univ.filter fun j : Fin k => (a j).1 = n - 1
  have hScard_le : S.card ≤ k := le_trans (Finset.card_le_univ S) (by simp)
  let T := Finset.univ.filter fun j : Fin k => k - S.card ≤ j.1
  have hST : S ⊆ T := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun u : Fin k => j.1 ≤ u.1) ⊆ S := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : (a j).1 ≤ (a u).1 := ha (Fin.mk_le_mk.mpr hu.2)
      have hu_lt : (a u).1 < n := (a u).2
      omega
    have hcard := Finset.card_le_card hsub
    have hfilt : (Finset.univ.filter fun u : Fin k => j.1 ≤ u.1).card = k - j.1 := by
      have := card_fin_filter_ge k (k - j.1) (by omega)
      convert this using 2
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt] at hcard
    omega
  have hTcard : T.card = S.card := card_fin_filter_ge k S.card hScard_le
  have hSeqT : S = T := Finset.eq_of_subset_of_card_le hST (le_of_eq hTcard)
  have hmem : i ∈ S ↔ i ∈ T := by rw [hSeqT]
  simpa only [S, T, maxCount, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

private lemma zeroCount_iff {k n : ℕ} {a : Fin k → Fin n} (ha : Monotone a) (i : Fin k) :
    (a i).1 = 0 ↔ i.1 < zeroCount a := by
  let S := Finset.univ.filter fun j : Fin k => (a j).1 = 0
  have hScard_le : S.card ≤ k := le_trans (Finset.card_le_univ S) (by simp)
  let T := Finset.univ.filter fun j : Fin k => j.1 < S.card
  have hST : S ⊆ T := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    have hsub : (Finset.univ.filter fun u : Fin k => u.1 < j.1 + 1) ⊆ S := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : (a u).1 ≤ (a j).1 := ha (Fin.mk_le_mk.mpr (by omega))
      omega
    have hcard := Finset.card_le_card hsub
    rw [card_fin_filter_lt k (j.1 + 1) (by omega)] at hcard
    omega
  have hTcard : T.card = S.card := card_fin_filter_lt k S.card hScard_le
  have hSeqT : S = T := Finset.eq_of_subset_of_card_le hST (le_of_eq hTcard)
  have hmem : i ∈ S ↔ i ∈ T := by rw [hSeqT]
  simpa only [S, T, zeroCount, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

private def shiftSeq {k n : ℕ} (hn : 1 ≤ n) (a : Fin k → Fin n) : Fin k → Fin n :=
  fun i =>
    if h : i.1 < maxCount a then ⟨0, by omega⟩
    else ⟨((a ⟨i.1 - maxCount a, by omega⟩).1 + 1) % n, Nat.mod_lt _ (by omega)⟩

private def shiftSeqInv {k n : ℕ} (hn : 1 ≤ n) (b : Fin k → Fin n) : Fin k → Fin n :=
  fun i =>
    if h : i.1 < k - zeroCount b then ⟨(b ⟨i.1 + zeroCount b, by omega⟩).1 - 1, by omega⟩
    else ⟨n - 1, by omega⟩

private lemma shiftSeq_val {k n : ℕ} (hn : 1 ≤ n) {a : Fin k → Fin n} (ha : Monotone a) (i : Fin k) :
    (shiftSeq hn a i).1 =
      if h : i.1 < maxCount a then 0 else (a ⟨i.1 - maxCount a, by omega⟩).1 + 1 := by
  dsimp only [shiftSeq]
  split_ifs with h
  · rfl
  · have hlt : (a ⟨i.1 - maxCount a, by omega⟩).1 < n - 1 := by
      have hne : (a ⟨i.1 - maxCount a, by omega⟩).1 ≠ n - 1 := by
        intro heq
        have hm := (maxCount_iff ha ⟨i.1 - maxCount a, by omega⟩).mp heq
        dsimp at hm
        have := i.2
        omega
      have hbound := (a ⟨i.1 - maxCount a, by omega⟩).2
      omega
    exact Nat.mod_eq_of_lt (by omega)

private lemma shiftSeq_mono {k n : ℕ} (hn : 1 ≤ n) {a : Fin k → Fin n} (ha : Monotone a) :
    Monotone (shiftSeq hn a) := by
  intro i j hij
  show (shiftSeq hn a i).1 ≤ (shiftSeq hn a j).1
  rw [shiftSeq_val hn ha i, shiftSeq_val hn ha j]
  split_ifs with hi hj
  · omega
  · omega
  · omega
  · have hle : (⟨i.1 - maxCount a, by omega⟩ : Fin k) ≤ ⟨j.1 - maxCount a, by omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have := ha hle
    omega

private lemma shiftSeqInv_mono {k n : ℕ} (hn : 1 ≤ n) {b : Fin k → Fin n} (hb : Monotone b) :
    Monotone (shiftSeqInv hn b) := by
  intro i j hij
  show (shiftSeqInv hn b i).1 ≤ (shiftSeqInv hn b j).1
  dsimp only [shiftSeqInv]
  split_ifs with hi hj
  · have hle : (⟨i.1 + zeroCount b, by omega⟩ : Fin k) ≤ ⟨j.1 + zeroCount b, by omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have hval : (b ⟨i.1 + zeroCount b, by omega⟩).1 ≤ (b ⟨j.1 + zeroCount b, by omega⟩).1 := hb hle
    dsimp; omega
  · have hlt := (b ⟨i.1 + zeroCount b, by omega⟩).2
    dsimp; omega
  · omega
  · exact le_refl _

private lemma zeroCount_shiftSeq {k n : ℕ} (hn : 1 ≤ n) {a : Fin k → Fin n} (ha : Monotone a) :
    zeroCount (shiftSeq hn a) = maxCount a := by
  have hc_le : maxCount a ≤ k := le_trans (Finset.card_le_univ _) (by simp)
  have heq : (Finset.univ.filter fun i : Fin k => (shiftSeq hn a i).1 = 0) =
      Finset.univ.filter fun i : Fin k => i.1 < maxCount a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftSeq_val hn ha i]
    split_ifs with h
    · simp [h]
    · simp [h]
  dsimp only [zeroCount]
  rw [heq, card_fin_filter_lt k (maxCount a) hc_le]

private lemma maxCount_shiftSeqInv {k n : ℕ} (hn : 1 ≤ n) {b : Fin k → Fin n} (hb : Monotone b) :
    maxCount (shiftSeqInv hn b) = zeroCount b := by
  have hz_le : zeroCount b ≤ k := le_trans (Finset.card_le_univ _) (by simp)
  have heq : (Finset.univ.filter fun i : Fin k => (shiftSeqInv hn b i).1 = n - 1) =
      Finset.univ.filter fun i : Fin k => k - zeroCount b ≤ i.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [shiftSeqInv]
    split_ifs with h
    · have hpos : (b ⟨i.1 + zeroCount b, by omega⟩).1 ≠ 0 := by
        intro heq
        have hz := (zeroCount_iff hb ⟨i.1 + zeroCount b, by omega⟩).mp heq
        dsimp at hz
        omega
      have hlt := (b ⟨i.1 + zeroCount b, by omega⟩).2
      dsimp; constructor <;> intro _ <;> omega
    · dsimp; constructor <;> intro _ <;> omega
  dsimp only [maxCount]
  rw [heq, card_fin_filter_ge k (zeroCount b) hz_le]

private lemma shiftSeqInv_shiftSeq {k n : ℕ} (hn : 1 ≤ n) {a : Fin k → Fin n} (ha : Monotone a) :
    shiftSeqInv hn (shiftSeq hn a) = a := by
  funext i
  apply Fin.ext
  have hz : zeroCount (shiftSeq hn a) = maxCount a := zeroCount_shiftSeq hn ha
  dsimp only [shiftSeqInv]
  by_cases h : i.1 < k - maxCount a
  · rw [dif_pos (by omega)]
    change (shiftSeq hn a ⟨i.1 + zeroCount (shiftSeq hn a), by omega⟩).1 - 1 = (a i).1
    rw [shiftSeq_val hn ha ⟨i.1 + zeroCount (shiftSeq hn a), by omega⟩]
    rw [dif_neg (by dsimp; omega)]
    have hidx : (⟨i.1 + zeroCount (shiftSeq hn a) - maxCount a, by omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; omega
  · rw [dif_neg (by omega)]
    change n - 1 = (a i).1
    symm
    exact (maxCount_iff ha i).mpr (by omega)

private lemma shiftSeq_shiftSeqInv {k n : ℕ} (hn : 1 ≤ n) {b : Fin k → Fin n} (hb : Monotone b) :
    shiftSeq hn (shiftSeqInv hn b) = b := by
  funext i
  apply Fin.ext
  have hm : maxCount (shiftSeqInv hn b) = zeroCount b := maxCount_shiftSeqInv hn hb
  rw [shiftSeq_val hn (shiftSeqInv_mono hn hb) i]
  by_cases h : i.1 < zeroCount b
  · rw [dif_pos (by omega)]
    symm
    exact (zeroCount_iff hb i).mpr h
  · rw [dif_neg (by omega)]
    dsimp only [shiftSeqInv]
    have hi2 := i.2
    rw [dif_pos (by omega)]
    change (b ⟨i.1 - maxCount (shiftSeqInv hn b) + zeroCount b, by omega⟩).1 - 1 + 1 = (b i).1
    have hidx : (⟨i.1 - maxCount (shiftSeqInv hn b) + zeroCount b, by omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    have hpos : (b i).1 ≠ 0 := by
      intro heq
      have := (zeroCount_iff hb i).mp heq
      omega
    omega

private lemma seqSum_shiftSeq {k n : ℕ} (hn : 1 ≤ n) {a : Fin k → Fin n} (ha : Monotone a) :
    seqSum (shiftSeq hn a) + maxCount a * n = seqSum a + k := by
  let c := maxCount a
  have hc_le : c ≤ k := le_trans (Finset.card_le_univ _) (by simp)
  have hlhs : seqSum (shiftSeq hn a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), ((a j).1 + 1) := by
    dsimp only [seqSum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < c)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < c), (shiftSeq hn a i).1 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [shiftSeq_val hn ha i, dif_pos (Finset.mem_filter.mp hi).2]
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun i hi => (⟨i.1 - c, by
      have := i.2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i hi
      have hge : ¬ i.1 < c := (Finset.mem_filter.mp hi).2
      have := i.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i1 hi1 i2 hi2 h
      have h1 : ¬ i1.1 < c := (Finset.mem_filter.mp hi1).2
      have h2 : ¬ i2.1 < c := (Finset.mem_filter.mp hi2).2
      have hv : i1.1 - c = i2.1 - c := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      have hlt : j.1 < k - c := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1 + c, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have hge : ¬ i.1 < c := (Finset.mem_filter.mp hi).2
      rw [shiftSeq_val hn ha i, dif_neg hge]
  have hrhs : seqSum a =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), (a j).1) + c * (n - 1) := by
    dsimp only [seqSum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < k - c)]
    congr 1
    have hhi : ∀ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < k - c), (a j).1 = n - 1 := by
      intro j hj
      exact (maxCount_iff ha j).mpr (by have := (Finset.mem_filter.mp hj).2; omega)
    rw [Finset.sum_congr rfl hhi, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin k => ¬ j.1 < k - c).card = c := by
      have := card_fin_filter_ge k c hc_le
      convert this using 2
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcard]
  have hplus1 : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), ((a j).1 + 1)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), (a j).1) + (k - c) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      card_fin_filter_lt k (k - c) (by omega)]
  rw [hlhs, hplus1, hrhs]
  have hcn : c * (n - 1) + c = c * n := by
    cases n with
    | zero => omega
    | succ n' => simp only [Nat.add_sub_cancel]; ring
  have hkc : k - c + c = k := by omega
  change (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), (a j).1) + (k - c) + c * n =
    (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < k - c), (a j).1) + c * (n - 1) + k
  omega

private def EGZ0 (n : ℕ) : Finset (Fin (n - 1) → Fin n) :=
  (MonoSeq (n - 1) n).filter fun a => seqSum a % n = (n * (n - 1) / 2) % n

private lemma card_egz0_mul (n : ℕ) (hn : 1 ≤ n) :
    n * (EGZ0 n).card = (2 * n - 2).choose (n - 1) := by
  let R (r : ℕ) : Finset (Fin (n - 1) → Fin n) :=
    (MonoSeq (n - 1) n).filter fun a => seqSum a % n = r
  have hstep : ∀ r < n, (R r).card = (R ((r + n - 1) % n)).card := by
    intro r hr
    refine Finset.card_bij (fun a _ => shiftSeq hn a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haM, hasum⟩ := Finset.mem_filter.mp ha
      have ha_mono : Monotone a := (Finset.mem_filter.mp haM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftSeq_mono hn ha_mono⟩, ?_⟩
      have hss := seqSum_shiftSeq hn ha_mono
      have hmod : (seqSum (shiftSeq hn a) + maxCount a * n) % n = (seqSum a + (n - 1)) % n := by
        rw [hss]
      rw [Nat.add_mul_mod_self_right] at hmod
      rw [hmod, Nat.add_mod, hasum, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      congr 1; omega
    · intro a1 ha1 a2 ha2 heq
      have h1 : Monotone a1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
      have h2 : Monotone a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
      rw [← shiftSeqInv_shiftSeq hn h1, ← shiftSeqInv_shiftSeq hn h2, heq]
    · intro b hb
      obtain ⟨hbM, hbsum⟩ := Finset.mem_filter.mp hb
      have hb_mono : Monotone b := (Finset.mem_filter.mp hbM).2
      let a := shiftSeqInv hn b
      have ha_mono : Monotone a := shiftSeqInv_mono hn hb_mono
      have hsh : shiftSeq hn a = b := shiftSeq_shiftSeqInv hn hb_mono
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mono⟩, ?_⟩, hsh⟩
      have hss := seqSum_shiftSeq hn ha_mono
      rw [hsh] at hss
      have h1 : (seqSum b + maxCount a * n + 1) % n = (seqSum a + (n - 1) + 1) % n := by
        rw [hss]
      have h2 : (seqSum a + (n - 1) + 1) % n = seqSum a % n := by
        rw [show seqSum a + (n - 1) + 1 = seqSum a + 1 * n by omega, Nat.add_mul_mod_self_right]
      have h3 : (seqSum b + maxCount a * n + 1) % n = (seqSum b + 1) % n := by
        rw [show seqSum b + maxCount a * n + 1 = (seqSum b + 1) + maxCount a * n by omega,
          Nat.add_mul_mod_self_right]
      rw [h2, h3] at h1
      rw [← h1]
      have hb1 : (seqSum b + 1) % n = (seqSum b % n + 1) % n := by
        rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [hb1, hbsum]
      have hb2 : ((r + n - 1) % n + 1) % n = (r + n - 1 + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod]
        symm
        rw [Nat.add_mod]
      rw [hb2, show r + n - 1 + 1 = r + 1 * n by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr]
  have hall_eq : ∀ r < n, (R r).card = (R 0).card := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r' ih =>
      have hst := hstep (r' + 1) hr
      have hmod : (r' + 1 + n - 1) % n = r' := by
        rw [show r' + 1 + n - 1 = r' + 1 * n by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hst
      exact hst.trans (ih (by omega))
  have hpart : MonoSeq (n - 1) n = (Finset.range n).biUnion R := by
    ext a
    simp only [R, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro ha; exact ⟨seqSum a % n, Nat.mod_lt _ (by omega), ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint R := by
    intro r1 _ r2 _ hne
    refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have htot := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, card_monoSeq (n - 1) n hn] at htot
  have hsum_eq : ∑ r ∈ Finset.range n, (R r).card = n * (R 0).card := by
    rw [Finset.sum_congr rfl (fun r hr => hall_eq r (Finset.mem_range.mp hr)),
      Finset.sum_const, smul_eq_mul, Finset.card_range]
  rw [hsum_eq] at htot
  have hegz : (EGZ0 n).card = (R 0).card := hall_eq ((n * (n - 1) / 2) % n) (Nat.mod_lt _ (by omega))
  rw [hegz, ← htot]
  congr 1; omega

/-! ### Section 3: Cyclic shift injection from `EGZ0 n` into `Landau n × Fin n` -/

private def IsLandau {n : ℕ} (t : Fin n → Fin n) : Prop :=
  Monotone t ∧
  (∑ i : Fin n, (t i).1) = n * (n - 1) / 2 ∧
  ∀ k ≤ n, k * (k - 1) / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (t i).1

private def Landau (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsLandau

private lemma sum_fin_lt_val (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), i.1) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < k' + 1) =
        insert (⟨k', by omega⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.1 < k')) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
    have heven : 2 ∣ k' * (k' - 1) := by
      rcases Nat.even_or_odd k' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩
    have heven2 : 2 ∣ (k' + 1) * k' := by
      rcases Nat.even_or_odd k' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    simp only [Nat.add_sub_cancel]
    have hmul : 2 * (k' + k' * (k' - 1) / 2) = 2 * ((k' + 1) * k' / 2) := by
      rw [mul_add, Nat.mul_div_cancel' heven, Nat.mul_div_cancel' heven2]
      cases k' with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; ring
    omega

private lemma sum_fin_val_int (n : ℕ) :
    (∑ i : Fin n, (i.1 : ℤ)) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have h := sum_fin_lt_val n n (le_refl n)
  have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
    ext i; simp [i.2]
  rw [hall] at h
  exact_mod_cast h

private lemma card_egz0_le_landau_mul (n : ℕ) (hn : 1 ≤ n) :
    (EGZ0 n).card ≤ (Landau n).card * n := by
  have htarget : ((Landau n) ×ˢ (Finset.univ : Finset (Fin n))).card = (Landau n).card * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← htarget]
  let mkB (a : Fin (n - 1) → Fin n) : Fin n → ℤ := fun i =>
    let a0 : Fin n → ℕ := fun j => if h : j.1 = 0 then 0 else (a ⟨j.1 - 1, by omega⟩).1
    let q : ℤ := (((n * (n - 1) / 2 : ℕ) : ℤ) - (∑ j : Fin n, (a0 j : ℤ))) / (n : ℤ)
    (a0 i : ℤ) + q
  let mkP (b : Fin n → ℤ) (r : ℕ) : ℤ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), (b i - (i.1 : ℤ))
  have hex_min : ∀ b : Fin n → ℤ, ∃ r : Fin n, ∀ s : Fin n, mkP b r.1 ≤ mkP b s.1 := fun b => by
    obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun r => mkP b r.1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨r, fun s => hr s (Finset.mem_univ s)⟩
  let mkR (a : Fin (n - 1) → Fin n) : Fin n := (hex_min (mkB a)).choose
  have hR_min : ∀ (a : Fin (n - 1) → Fin n) (s : Fin n),
      mkP (mkB a) (mkR a).1 ≤ mkP (mkB a) s.1 := fun a => (hex_min (mkB a)).choose_spec
  let mkT_int (b : Fin n → ℤ) (r : Fin n) (i : Fin n) : ℤ :=
    if h : i.1 < n - r.1 then b ⟨i.1 + r.1, by omega⟩ - (r.1 : ℤ)
    else b ⟨i.1 + r.1 - n, by omega⟩ + ((n - r.1 : ℕ) : ℤ)
  have hB_props : ∀ a ∈ EGZ0 n,
      Monotone (mkB a) ∧
      (∀ i j : Fin n, mkB a i - mkB a j ≤ (n - 1 : ℤ)) ∧
      (∑ i : Fin n, mkB a i) = ((n * (n - 1) / 2 : ℕ) : ℤ) ∧
      (∀ i : Fin (n - 1), mkB a ⟨i.1 + 1, by omega⟩ - mkB a ⟨0, by omega⟩ = ((a i).1 : ℤ)) := by
    intro a ha
    obtain ⟨haM, hasum⟩ := Finset.mem_filter.mp ha
    have ha_mono : Monotone a := (Finset.mem_filter.mp haM).2
    let a0 : Fin n → ℕ := fun j => if h : j.1 = 0 then 0 else (a ⟨j.1 - 1, by omega⟩).1
    have ha0_sum : ∑ j : Fin n, a0 j = seqSum a := by
      dsimp only [seqSum]
      have h0 : a0 ⟨0, by omega⟩ = 0 := dif_pos rfl
      rw [← Finset.add_sum_erase Finset.univ a0 (Finset.mem_univ ⟨0, by omega⟩), h0, zero_add]
      refine Finset.sum_bij (fun j hj => (⟨j.1 - 1, by
        have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
        have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
        omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 heq
        have h1 : j1.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
        have h2 : j2.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj2).1 (Fin.ext h)
        have hv : j1.1 - 1 = j2.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i _
        have hi := i.2
        exact ⟨⟨i.1 + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
          Fin.ext (by change (i.1 + 1) - 1 = i.1; omega)⟩
      · intro j hj
        have hne : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        dsimp only [a0]; rw [dif_neg hne]
    have hdiv : (n : ℤ) ∣ (((n * (n - 1) / 2 : ℕ) : ℤ) - (∑ j : Fin n, (a0 j : ℤ))) := by
      have hcast : (∑ j : Fin n, (a0 j : ℤ)) = ((seqSum a : ℕ) : ℤ) := by
        rw [← ha0_sum]; push_cast; rfl
      rw [hcast]
      refine Int.dvd_iff_emod_eq_zero.mpr ?_
      have h1 : (((n * (n - 1) / 2 : ℕ) : ℤ) - (seqSum a : ℤ)) % (n : ℤ) =
          (((n * (n - 1) / 2 : ℕ) : ℤ) % (n : ℤ) - (seqSum a : ℤ) % (n : ℤ)) % (n : ℤ) :=
        Int.sub_emod _ _ _
      rw [h1]
      have h2 : ((seqSum a : ℕ) : ℤ) % (n : ℤ) = ((n * (n - 1) / 2 : ℕ) : ℤ) % (n : ℤ) := by
        exact_mod_cast hasum
      rw [h2, sub_self, Int.zero_emod]
    let q : ℤ := (((n * (n - 1) / 2 : ℕ) : ℤ) - (∑ j : Fin n, (a0 j : ℤ))) / (n : ℤ)
    have hnq : (n : ℤ) * q = ((n * (n - 1) / 2 : ℕ) : ℤ) - (∑ j : Fin n, (a0 j : ℤ)) :=
      Int.mul_ediv_cancel' hdiv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [mkB]
      have ha0_le : a0 i ≤ a0 j := by
        dsimp only [a0]
        split_ifs with hi hj
        · omega
        · omega
        · omega
        · exact ha_mono (Fin.mk_le_mk.mpr (by omega))
      linarith [show (a0 i : ℤ) ≤ (a0 j : ℤ) by exact_mod_cast ha0_le]
    · intro i j
      dsimp only [mkB]
      have hi_le : a0 i ≤ n - 1 := by
        dsimp only [a0]; split_ifs with hi
        · omega
        · have := (a ⟨i.1 - 1, by omega⟩).2; omega
      have h1 : (a0 i : ℤ) ≤ (n - 1 : ℤ) := by
        have : (a0 i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hi_le
        rw [Nat.cast_sub hn] at this; exact this
      have h2 : (0 : ℤ) ≤ (a0 j : ℤ) := Nat.cast_nonneg _
      linarith
    · change (∑ i : Fin n, ((a0 i : ℤ) + q)) = ((n * (n - 1) / 2 : ℕ) : ℤ)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith [hnq]
    · intro i
      have hi := i.2
      dsimp only [mkB]
      have h1 : a0 ⟨i.1 + 1, by omega⟩ = (a i).1 := by
        dsimp only [a0]; rw [dif_neg (by omega)]
        congr 2
      have h0 : a0 ⟨0, by omega⟩ = 0 := dif_pos rfl
      change (a0 ⟨i.1 + 1, by omega⟩ : ℤ) + q - ((a0 ⟨0, by omega⟩ : ℤ) + q) = ((a i).1 : ℤ)
      rw [h1, h0]; simp
  have hP_step : ∀ (b : Fin n → ℤ) (r : ℕ) (hr : r < n),
      mkP b (r + 1) = mkP b r + (b ⟨r, hr⟩ - (r : ℤ)) := by
    intro b r hr
    dsimp only [mkP]
    have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < r + 1) =
        insert (⟨r, hr⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.1 < r)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  have hP_zero : ∀ b : Fin n → ℤ, mkP b 0 = 0 := fun b => by simp [mkP]
  have hP_n : ∀ a ∈ EGZ0 n, mkP (mkB a) n = 0 := fun a ha => by
    dsimp only [mkP]
    have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
      ext i; simp
    rw [hall, Finset.sum_sub_distrib, (hB_props a ha).2.2.1, sum_fin_val_int, sub_self]
  have hT_bounds : ∀ a ∈ EGZ0 n, ∀ i : Fin n,
      0 ≤ mkT_int (mkB a) (mkR a) i ∧ mkT_int (mkB a) (mkR a) i < (n : ℤ) := by
    intro a ha i
    obtain ⟨hb_mono, hb_diff, _, _⟩ := hB_props a ha
    let b := mkB a
    let r := mkR a
    have hr_le : ∀ s : ℕ, s ≤ n → mkP b r.1 ≤ mkP b s := fun s hs => by
      by_cases hsn : s < n
      · exact hR_min a ⟨s, hsn⟩
      · have hseq : s = n := by omega
        subst hseq; rw [hP_n a ha, ← hP_zero b]
        exact hR_min a ⟨0, by omega⟩
    have hbr_ge : (r.1 : ℤ) ≤ b r := by
      have h1 := hr_le (r.1 + 1) (by omega)
      rw [hP_step b r.1 r.2] at h1
      linarith
    have htop_le : ∀ j : Fin n, (j.1 < r.1 → b j + ((n - r.1 : ℕ) : ℤ) < (n : ℤ)) ∧
        (r.1 = 0 → b j < (n : ℤ)) := by
      intro j
      constructor
      · intro hjr
        have hrm1 : b ⟨r.1 - 1, by omega⟩ ≤ ((r.1 - 1 : ℕ) : ℤ) := by
          have h1 := hr_le (r.1 - 1) (by omega)
          have h2 := hP_step b (r.1 - 1) (by omega)
          rw [show r.1 - 1 + 1 = r.1 by omega] at h2
          linarith
        have hle : b j ≤ b ⟨r.1 - 1, by omega⟩ := hb_mono (Fin.mk_le_mk.mpr (by omega))
        have hc1 : ((r.1 - 1 : ℕ) : ℤ) + 1 = (r.1 : ℤ) := by exact_mod_cast (by omega : r.1 - 1 + 1 = r.1)
        have hc2 : ((n - r.1 : ℕ) : ℤ) + (r.1 : ℤ) = (n : ℤ) := by exact_mod_cast (by omega : n - r.1 + r.1 = n)
        linarith
      · intro hr0
        have hnm1 : b ⟨n - 1, by omega⟩ ≤ ((n - 1 : ℕ) : ℤ) := by
          have h1 := hr_le (n - 1) (by omega)
          have h2 := hP_step b (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega, hP_n a ha] at h2
          rw [hr0, hP_zero b] at h1
          linarith
        have hle : b j ≤ b ⟨n - 1, by omega⟩ := hb_mono (Fin.mk_le_mk.mpr (by omega))
        have hc : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        linarith
    dsimp only [mkT_int]
    split_ifs with hi
    · constructor
      · have hle : b r ≤ b ⟨i.1 + r.1, by omega⟩ := hb_mono (Fin.le_def.mpr (by dsimp; omega))
        linarith
      · by_cases hr0 : r.1 = 0
        · have hr0z : (r.1 : ℤ) = 0 := by exact_mod_cast hr0
          rw [hr0z, sub_zero]
          exact (htop_le ⟨i.1 + r.1, by omega⟩).2 hr0
        · have hd := hb_diff ⟨i.1 + r.1, by omega⟩ ⟨r.1 - 1, by omega⟩
          have hrm1 : b ⟨r.1 - 1, by omega⟩ ≤ ((r.1 - 1 : ℕ) : ℤ) := by
            have h1 := hr_le (r.1 - 1) (by omega)
            have h2 := hP_step b (r.1 - 1) (by omega)
            rw [show r.1 - 1 + 1 = r.1 by omega] at h2
            linarith
          have hc1 : ((r.1 - 1 : ℕ) : ℤ) + 1 = (r.1 : ℤ) := by exact_mod_cast (by omega : r.1 - 1 + 1 = r.1)
          linarith
    · constructor
      · have hi2 := i.2
        have hd := hb_diff r ⟨i.1 + r.1 - n, by omega⟩
        have hc2 : ((n - r.1 : ℕ) : ℤ) + (r.1 : ℤ) = (n : ℤ) := by exact_mod_cast (by omega : n - r.1 + r.1 = n)
        linarith
      · have hi2 := i.2
        exact (htop_le ⟨i.1 + r.1 - n, by omega⟩).1 (by dsimp; omega)
  let mkT (a : Fin (n - 1) → Fin n) : Fin n → Fin n := fun i =>
    if h : 0 ≤ mkT_int (mkB a) (mkR a) i ∧ mkT_int (mkB a) (mkR a) i < (n : ℤ) then
      ⟨(mkT_int (mkB a) (mkR a) i).toNat, by omega⟩
    else ⟨0, by omega⟩
  have hmkT_coe : ∀ a ∈ EGZ0 n, ∀ i : Fin n, ((mkT a i).1 : ℤ) = mkT_int (mkB a) (mkR a) i := by
    intro a ha i
    have hb := hT_bounds a ha i
    dsimp only [mkT]
    rw [dif_pos hb]
    exact Int.toNat_of_nonneg hb.1
  have hsum_prefix : ∀ a ∈ EGZ0 n, ∀ k ≤ n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (((mkT a i).1 : ℤ) - (i.1 : ℤ))) =
        if k ≤ n - (mkR a).1 then
          mkP (mkB a) ((mkR a).1 + k) - mkP (mkB a) (mkR a).1
        else
          mkP (mkB a) (k - (n - (mkR a).1)) - mkP (mkB a) (mkR a).1 := by
    intro a ha k hk
    let b := mkB a
    let r := mkR a
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (((mkT a i).1 : ℤ) - (i.1 : ℤ))) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (mkT_int b r i - (i.1 : ℤ)) :=
      Finset.sum_congr rfl fun i _ => by rw [hmkT_coe a ha i]
    rw [hcongr]
    have hP_interval : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ n →
        mkP b hi - mkP b lo =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => lo ≤ j.1 ∧ j.1 < hi), (b j - (j.1 : ℤ)) := by
      intro lo hi hlo hhi
      dsimp only [mkP]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.1 < lo)
          (Finset.univ.filter fun j : Fin n => lo ≤ j.1 ∧ j.1 < hi) := by
        refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Finset.univ.filter (fun j : Fin n => j.1 < hi) =
          (Finset.univ.filter fun j : Fin n => j.1 < lo) ∪
          (Finset.univ.filter fun j : Fin n => lo ≤ j.1 ∧ j.1 < hi) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    split_ifs with hkn
    · rw [hP_interval r.1 (r.1 + k) (by omega) (by omega)]
      refine Finset.sum_bij (fun i hi => (⟨i.1 + r.1, by
        have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have hv : i1.1 + r.1 = i2.1 + r.1 := congrArg Fin.val h; omega)
      · intro j hj
        have := (Finset.mem_filter.mp hj).2
        have := j.2
        exact ⟨⟨j.1 - r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro i hi
        have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
        dsimp only [mkT_int]
        rw [dif_pos (by omega)]
        push_cast; ring
    · have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < k) =
          (Finset.univ.filter fun i : Fin n => i.1 < n - r.1) ∪
          (Finset.univ.filter fun i : Fin n => n - r.1 ≤ i.1 ∧ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.1 < n - r.1)
          (Finset.univ.filter fun i : Fin n => n - r.1 ≤ i.1 ∧ i.1 < k) := by
        refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpart1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < n - r.1), (mkT_int b r i - (i.1 : ℤ))) =
          mkP b n - mkP b r.1 := by
        rw [hP_interval r.1 n (by omega) (le_refl n)]
        refine Finset.sum_bij (fun i hi => (⟨i.1 + r.1, by
          have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i hi
          have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by have hv : i1.1 + r.1 = i2.1 + r.1 := congrArg Fin.val h; omega)
        · intro j hj
          have := (Finset.mem_filter.mp hj).2
          have := j.2
          exact ⟨⟨j.1 - r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i hi
          have hlt : i.1 < n - r.1 := (Finset.mem_filter.mp hi).2
          dsimp only [mkT_int]
          rw [dif_pos hlt]
          push_cast; ring
      have hpart2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => n - r.1 ≤ i.1 ∧ i.1 < k),
            (mkT_int b r i - (i.1 : ℤ))) = mkP b (k - (n - r.1)) := by
        dsimp only [mkP]
        refine Finset.sum_bij (fun i hi => (⟨i.1 + r.1 - n, by
          have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i hi
          have := (Finset.mem_filter.mp hi).2
          have := i.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i1 hi1 i2 hi2 h
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have hv : i1.1 + r.1 - n = i2.1 + r.1 - n := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          have := (Finset.mem_filter.mp hj).2
          have := j.2
          exact ⟨⟨j.1 + (n - r.1), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          have := i.2
          dsimp only [mkT_int]
          rw [dif_neg (by omega)]
          have hc1 : ((i.1 + r.1 - n : ℕ) : ℤ) + (n : ℤ) = (i.1 : ℤ) + (r.1 : ℤ) := by
            exact_mod_cast (by omega : i.1 + r.1 - n + n = i.1 + r.1)
          have hc2 : ((n - r.1 : ℕ) : ℤ) + (r.1 : ℤ) = (n : ℤ) := by
            exact_mod_cast (by omega : n - r.1 + r.1 = n)
          linarith
      rw [hpart1, hpart2, hP_n a ha]
      ring
  refine Finset.card_le_card_of_injOn (fun a => (mkT a, mkR a)) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, Finset.mem_univ _⟩
    · -- Monotone (mkT a)
      intro i j hij
      obtain ⟨hb_mono, hb_diff, _, _⟩ := hB_props a ha
      show (mkT a i).1 ≤ (mkT a j).1
      have h1 := hmkT_coe a ha i
      have h2 := hmkT_coe a ha j
      suffices hle_int : mkT_int (mkB a) (mkR a) i ≤ mkT_int (mkB a) (mkR a) j by
        have : ((mkT a i).1 : ℤ) ≤ ((mkT a j).1 : ℤ) := by rw [h1, h2]; exact hle_int
        exact_mod_cast this
      dsimp only [mkT_int]
      split_ifs with hi hj
      · have hle : (⟨i.1 + (mkR a).1, by omega⟩ : Fin n) ≤ ⟨j.1 + (mkR a).1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        have := hb_mono hle
        linarith
      · have hj2 := j.2
        have hd := hb_diff ⟨i.1 + (mkR a).1, by omega⟩ ⟨j.1 + (mkR a).1 - n, by omega⟩
        have hc : ((n - (mkR a).1 : ℕ) : ℤ) + ((mkR a).1 : ℤ) = (n : ℤ) := by
          exact_mod_cast (by omega : n - (mkR a).1 + (mkR a).1 = n)
        linarith
      · omega
      · have hi2 := i.2; have hj2 := j.2
        have hle : (⟨i.1 + (mkR a).1 - n, by omega⟩ : Fin n) ≤ ⟨j.1 + (mkR a).1 - n, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        have := hb_mono hle
        linarith
    · -- Total sum = n * (n - 1) / 2
      have hpref := hsum_prefix a ha n (le_refl n)
      have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
        ext i; simp
      rw [hall, Finset.sum_sub_distrib, sum_fin_val_int] at hpref
      have hzero : (∑ i : Fin n, ((mkT a i).1 : ℤ)) - ((n * (n - 1) / 2 : ℕ) : ℤ) = 0 := by
        rw [hpref]
        split_ifs with h0
        · have hr0 : (mkR a).1 = 0 := by omega
          rw [hr0, zero_add, hP_n a ha, hP_zero]; ring
        · rw [show n - (n - (mkR a).1) = (mkR a).1 by omega, sub_self]
      have hcast : ((∑ i : Fin n, (mkT a i).1 : ℕ) : ℤ) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; linarith [hzero]
      exact_mod_cast hcast
    · -- Landau prefix inequality
      intro k hk
      have hpref := hsum_prefix a ha k hk
      rw [Finset.sum_sub_distrib] at hpref
      have hidx : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (i.1 : ℤ)) =
          ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        have := sum_fin_lt_val n k hk
        exact_mod_cast this
      rw [hidx] at hpref
      have hnn : 0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), ((mkT a i).1 : ℤ)) -
          ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        rw [hpref]
        split_ifs with hkn
        · by_cases hlt : (mkR a).1 + k < n
          · have hmin := hR_min a ⟨(mkR a).1 + k, hlt⟩; dsimp at hmin; linarith
          · have heq : (mkR a).1 + k = n := by omega
            rw [heq, hP_n a ha]
            have h0 := hP_zero (mkB a)
            have hmin := hR_min a ⟨0, by omega⟩; dsimp at hmin; linarith
        · have hmin := hR_min a ⟨k - (n - (mkR a).1), by omega⟩; dsimp at hmin; linarith
      have hle : ((k * (k - 1) / 2 : ℕ) : ℤ) ≤
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (mkT a i).1 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; linarith [hnn]
      exact_mod_cast hle
  · -- Injectivity of a ↦ (mkT a, mkR a)
    intro a1 ha1 a2 ha2 heq
    have hT_eq : mkT a1 = mkT a2 := congrArg Prod.fst heq
    have hR_eq : mkR a1 = mkR a2 := congrArg Prod.snd heq
    have hB_eq : mkB a1 = mkB a2 := by
      funext j
      have hj2 := j.2
      by_cases hj : (mkR a1).1 ≤ j.1
      · let i : Fin n := ⟨j.1 - (mkR a1).1, by omega⟩
        have hi_val : i.1 = j.1 - (mkR a1).1 := rfl
        have h1 := hmkT_coe a1 ha1 i
        have h2 := hmkT_coe a2 ha2 i
        rw [hT_eq] at h1
        have heq_int : mkT_int (mkB a1) (mkR a1) i = mkT_int (mkB a2) (mkR a2) i :=
          h1.symm.trans h2
        rw [← hR_eq] at heq_int
        dsimp only [mkT_int] at heq_int
        rw [dif_pos (show i.1 < n - (mkR a1).1 by omega),
            dif_pos (show i.1 < n - (mkR a1).1 by omega)] at heq_int
        have hidx : (⟨i.1 + (mkR a1).1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at heq_int
        linarith
      · let i : Fin n := ⟨j.1 + n - (mkR a1).1, by omega⟩
        have hi_val : i.1 = j.1 + n - (mkR a1).1 := rfl
        have h1 := hmkT_coe a1 ha1 i
        have h2 := hmkT_coe a2 ha2 i
        rw [hT_eq] at h1
        have heq_int : mkT_int (mkB a1) (mkR a1) i = mkT_int (mkB a2) (mkR a2) i :=
          h1.symm.trans h2
        rw [← hR_eq] at heq_int
        dsimp only [mkT_int] at heq_int
        rw [dif_neg (show ¬ i.1 < n - (mkR a1).1 by omega),
            dif_neg (show ¬ i.1 < n - (mkR a1).1 by omega)] at heq_int
        have hidx : (⟨i.1 + (mkR a1).1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at heq_int
        linarith
    funext i
    have h1 := (hB_props a1 ha1).2.2.2 i
    have h2 := (hB_props a2 ha2).2.2.2 i
    rw [hB_eq] at h1
    have hval : ((a1 i).1 : ℤ) = ((a2 i).1 : ℤ) := h1.symm.trans h2
    exact Fin.ext (by exact_mod_cast hval)

/-! ### Section 4: Landau's theorem (sufficiency) -/

private def deg {n : ℕ} (T : Tournament n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (T.arc i)).card

private lemma sum_landau_subset {n : ℕ} {t : Fin n → Fin n} (ht : IsLandau t) (R : Finset (Fin n)) :
    R.card * (R.card - 1) / 2 ≤ ∑ i ∈ R, (t i).1 := by
  let e : Fin R.card ≃o ↥R := R.orderIsoOfFin rfl
  have hge : ∀ j : Fin R.card, j.1 ≤ (e j).1.1 := fun j => by
    have hj0 : 0 < R.card := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
    have hle := strictMono_add_le (g := fun u => (e u).1) (fun u v huv => e.strictMono huv)
      (i := ⟨0, hj0⟩) (j := j) (Fin.le_def.mpr (Nat.zero_le _))
    dsimp at hle
    omega
  have hR_le : R.card ≤ n := le_trans (Finset.card_le_univ R) (by simp)
  calc R.card * (R.card - 1) / 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < R.card), (t i).1 := ht.2.2 R.card hR_le
    _ = ∑ j : Fin R.card, (t ⟨j.1, by omega⟩).1 := by
        refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin R.card))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
    _ ≤ ∑ j : Fin R.card, (t (e j).1).1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hle : (⟨j.1, by omega⟩ : Fin n) ≤ (e j).1 := Fin.le_def.mpr (hge j)
        exact ht.1 hle
    _ = ∑ i ∈ R, (t i).1 := by
        refine Finset.sum_bij (fun j _ => (e j).1)
          (fun j _ => (e j).2)
          (fun j1 _ j2 _ h => e.injective (Subtype.ext h))
          (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _,
            congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩)
          (fun _ _ => rfl)

private lemma tournament_sum_deg_closed {n : ℕ} (T : Tournament n) (R : Finset (Fin n))
    (hclosed : ∀ u ∈ R, ∀ v, T.arc u v → v ∈ R) :
    2 * ∑ u ∈ R, deg T u = R.card * (R.card - 1) := by
  have hdeg_R : ∀ u ∈ R, deg T u = (R.filter (T.arc u)).card := by
    intro u hu
    dsimp only [deg]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hclosed u hu v h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hdeg_R]
  have hswap : (∑ u ∈ R, (R.filter (T.arc u)).card) =
      ∑ u ∈ R, (R.filter (fun v => T.arc v u)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hadd : (∑ u ∈ R, (R.filter (T.arc u)).card) +
      (∑ u ∈ R, (R.filter (fun v => T.arc v u)).card) = R.card * (R.card - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ u ∈ R, (R.filter (T.arc u)).card + (R.filter (fun v => T.arc v u)).card =
        R.card - 1 := by
      intro u hu
      have hdisj : Disjoint (R.filter (T.arc u)) (R.filter (fun v => T.arc v u)) := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        have huv := (Finset.mem_filter.mp h1).2
        have hvu := (Finset.mem_filter.mp h2).2
        have hne : u ≠ v := fun h => by subst h; exact T.loopless u huv
        exact ((T.orientation u v hne).mp huv) hvu
      have hunion : R.filter (T.arc u) ∪ R.filter (fun v => T.arc v u) = R.erase u := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hvR, huv⟩ | ⟨hvR, hvu⟩)
          · exact ⟨fun h => by subst h; exact T.loopless v huv, hvR⟩
          · exact ⟨fun h => by subst h; exact T.loopless v hvu, hvR⟩
        · rintro ⟨hvu_ne, hvR⟩
          by_cases huv : T.arc u v
          · exact Or.inl ⟨hvR, huv⟩
          · exact Or.inr ⟨hvR, (T.orientation u v hvu_ne.symm).not.mp huv |> not_not.mp⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  omega

private lemma exists_walk_of_reflTransGen {n : ℕ} (T : Tournament n) {u w : Fin n}
    (h : Relation.ReflTransGen T.arc u w) :
    ∃ L : List (Fin n), L.head? = some u ∧ L.getLast? = some w ∧ L.IsChain T.arc := by
  induction h with
  | refl =>
    exact ⟨[u], rfl, rfl, List.isChain_singleton u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, hhead, hlast, hchain⟩ := ih
    refine ⟨L ++ [c], ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton c, fun x hx y hy => ?_⟩
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact hbc

private lemma landau_realizable {n : ℕ} {t : Fin n → Fin n} (ht : IsLandau t) :
    ∃ T : Tournament n, score T = Finset.univ.val.map (fun i => (t i).1) := by
  let dist (T : Tournament n) : ℕ :=
    ∑ i : Fin n, Int.natAbs ((deg T i : ℤ) - ((t i).1 : ℤ))
  have hT_nonempty : Nonempty (Tournament n) :=
    ⟨{ arc := fun i j => i < j
       loopless := fun i => lt_irrefl i
       orientation := fun i j hij => ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (not_lt.mp h) hij⟩ }⟩
  have hex_dist : ∃ d : ℕ, ∃ T : Tournament n, dist T = d := by
    obtain ⟨T0⟩ := hT_nonempty
    exact ⟨dist T0, T0, rfl⟩
  obtain ⟨T, hTmin⟩ := Nat.find_spec hex_dist
  have hleast : ∀ T' : Tournament n, dist T ≤ dist T' := fun T' => by
    rw [hTmin]
    exact Nat.find_min' hex_dist ⟨T', rfl⟩
  have hsum_deg : ∑ i : Fin n, deg T i = n * (n - 1) / 2 := by
    have h2 := tournament_sum_deg_closed T Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hdist0 : dist T = 0 := by
    by_contra hne0
    have hex_u : ∃ u : Fin n, (t u).1 < deg T u := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ i : Fin n, deg T i = (t i).1 := by
        intro i
        by_contra hnei
        have hlt : deg T i < (t i).1 := lt_of_le_of_ne (hall i) hnei
        have hsum_lt : ∑ j : Fin n, deg T j < ∑ j : Fin n, (t j).1 :=
          Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
        rw [hsum_deg, ht.2.1] at hsum_lt
        exact lt_irrefl _ hsum_lt
      apply hne0
      exact Finset.sum_eq_zero fun i _ => by rw [heq_all i, sub_self]; rfl
    obtain ⟨u, hu⟩ := hex_u
    let R : Finset (Fin n) := Finset.univ.filter fun w => Relation.ReflTransGen T.arc u w
    have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hR_closed : ∀ v ∈ R, ∀ w, T.arc v w → w ∈ R := fun v hv w hvw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hv).2 hvw⟩
    by_cases hall_ge : ∀ w ∈ R, (t w).1 ≤ deg T w
    · have hsum_lt : ∑ w ∈ R, (t w).1 < ∑ w ∈ R, deg T w :=
        Finset.sum_lt_sum hall_ge ⟨u, huR, hu⟩
      have h2 := tournament_sum_deg_closed T R hR_closed
      have hland := sum_landau_subset ht R
      have heven : 2 * (R.card * (R.card - 1) / 2) = R.card * (R.card - 1) := by
        have hdvd : 2 ∣ R.card * (R.card - 1) := by
          rcases Nat.even_or_odd R.card with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; exact ⟨m * (m + m - 1), by ring⟩
          · rw [hm]; exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩
        exact Nat.mul_div_cancel' hdvd
      omega
    · push Not at hall_ge
      obtain ⟨w, hwR, hw⟩ := hall_ge
      have huw : u ≠ w := fun h => by subst h; omega
      have hwalk_ex : ∃ len : ℕ, ∃ L : List (Fin n),
          L.length = len ∧ L.head? = some u ∧ L.getLast? = some w ∧ L.IsChain T.arc := by
        obtain ⟨L, hh, hl, hc⟩ := exists_walk_of_reflTransGen T (Finset.mem_filter.mp hwR).2
        exact ⟨L.length, L, rfl, hh, hl, hc⟩
      obtain ⟨L, hLlen, hLhead, hLlast, hLchain⟩ := Nat.find_spec hwalk_ex
      have hLmin : ∀ L' : List (Fin n),
          L'.head? = some u → L'.getLast? = some w → L'.IsChain T.arc → L.length ≤ L'.length :=
        fun L' hh hl hc => by
          rw [hLlen]
          exact Nat.find_min' hwalk_ex ⟨L', rfl, hh, hl, hc⟩
      have hLlen_ge2 : 2 ≤ L.length := by
        cases L with
        | nil => simp at hLhead
        | cons x xs =>
          cases xs with
          | nil =>
            simp at hLhead hLlast
            exact absurd (hLhead.symm.trans hLlast) huw
          | cons y ys => simp
      have hL0 : L[0] = u := by
        cases L with
        | nil => simp at hLhead
        | cons x xs => simpa using hLhead
      have hLend : L[L.length - 1] = w := by
        have hne : L ≠ [] := by intro h; rw [h] at hLhead; simp at hLhead
        have := List.getLast?_eq_some_getLast hne
        rw [hLlast, Option.some.injEq] at this
        exact (List.getLast_eq_getElem hne).symm.trans this.symm
      have hLadj : ∀ (i : ℕ) (hi : i + 1 < L.length), T.arc L[i] L[i + 1] :=
        fun i hi => List.isChain_iff_getElem.mp hLchain i hi
      have hLnodup : L.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        dsimp at hij
        by_contra hne
        have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
        wlog hlt : i < j generalizing i j
        · exact this j hj i hi hij.symm (Ne.symm hne) hij_ne.symm (by omega)
        let L' := L.take (i + 1) ++ L.drop (j + 1)
        have hL'_len : L'.length < L.length := by
          simp only [L', List.length_append, List.length_take, List.length_drop]
          omega
        have hL'_head : L'.head? = some u := by
          have htake_ne : L.take (i + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          rw [List.head?_append_of_ne_nil _ htake_ne]
          cases L with
          | nil => simp at hLhead
          | cons x xs => simpa using hLhead
        have hL'_last : L'.getLast? = some w := by
          by_cases hdrop_ne : L.drop (j + 1) = []
          · have hj_last : j = L.length - 1 := by
              have := congrArg List.length hdrop_ne; simp only [List.length_drop, List.length_nil] at this; omega
            rw [show L' = L.take (i + 1) by simp [L', hdrop_ne]]
            have hne1 : L.take (i + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem]
            congr 1
            have hlen1 : (L.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
            rw [List.getElem_take]
            have hidx : (L.take (i + 1)).length - 1 = i := by omega
            simp only [hidx]
            rw [hij]
            simp only [hj_last, hLend]
          · rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
            have hne2 : L.drop (j + 1) ≠ [] := hdrop_ne
            have hpos : 0 < (L.drop (j + 1)).length := List.length_pos_iff.mpr hne2
            simp only [List.length_drop] at hpos
            rw [List.getLast?_eq_some_getLast hne2, List.getLast_eq_getElem, List.getElem_drop]
            have : j + 1 + ((L.drop (j + 1)).length - 1) = L.length - 1 := by
              simp only [List.length_drop]; omega
            simp only [this, hLend]
        have hL'_chain : L'.IsChain T.arc := by
          rw [List.isChain_append]
          refine ⟨hLchain.take (i + 1), hLchain.drop (j + 1), fun x hx y hy => ?_⟩
          have hne1 : L.take (i + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hx
          have hx_eq : x = L[i] := by
            rw [← hx, List.getLast_eq_getElem, List.getElem_take]
            have hlen1 : (L.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
            simp only [show (L.take (i + 1)).length - 1 = i by omega]
          have hj1 : j + 1 < L.length := by
            by_contra hge
            have : L.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [this] at hy; simp at hy
          have hne2 : L.drop (j + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
          rw [List.head?_eq_some_head hne2, Option.mem_def, Option.some.injEq] at hy
          have hy_eq : y = L[j + 1] := by
            rw [← hy, List.head_eq_getElem, List.getElem_drop]
          rw [hx_eq, hy_eq, hij]
          exact hLadj j hj1
        have := hLmin L' hL'_head hL'_last hL'_chain
        omega
      -- Define flipped tournament T' reversing every consecutive edge of L
      let onPath (x y : Fin n) : Prop :=
        ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = x ∧ L[i + 1] = y
      have honPath_arc : ∀ x y, onPath x y → T.arc x y := by
        rintro x y ⟨i, hi, rfl, rfl⟩; exact hLadj i hi
      have honPath_asym : ∀ x y, onPath x y → ¬ onPath y x := by
        rintro x y ⟨i, hi, hix, hiy⟩ ⟨j, hj, hjy, hjx⟩
        have h1 : i = j + 1 := by
          have := (List.nodup_iff_injective_getElem.mp hLnodup) (a₁ := ⟨i, by omega⟩)
            (a₂ := ⟨j + 1, hj⟩) (hix.trans hjx.symm)
          exact congrArg Fin.val this
        have h2 : i + 1 = j := by
          have := (List.nodup_iff_injective_getElem.mp hLnodup) (a₁ := ⟨i + 1, hi⟩)
            (a₂ := ⟨j, by omega⟩) (hiy.trans hjy.symm)
          exact congrArg Fin.val this
        omega
      let T' : Tournament n :=
        { arc := fun x y => if onPath x y then False else if onPath y x then True else T.arc x y
          loopless := fun x => by
            have hno : ¬ onPath x x := fun h => T.loopless x (honPath_arc x x h)
            simp [hno, T.loopless x]
          orientation := fun x y hxy => by
            by_cases h1 : onPath x y
            · have h2 : ¬ onPath y x := honPath_asym x y h1
              simp [h1, h2]
            · by_cases h2 : onPath y x
              · simp [h1, h2]
              · simp [h1, h2, T.orientation x y hxy] }
      have hdeg_T' : ∀ v : Fin n,
          deg T' v = if v = u then deg T u - 1 else if v = w then deg T w + 1 else deg T v := by
        intro v
        by_cases hvL : v ∈ L
        · obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp hvL
          have hidx_uniq : ∀ (i : ℕ) (hi : i < L.length), L[i] = v → i = j := fun i hi hLi => by
            have := (List.nodup_iff_injective_getElem.mp hLnodup) (a₁ := ⟨i, hi⟩)
              (a₂ := ⟨j, hj⟩) (hLi.trans hLj.symm)
            exact congrArg Fin.val this
          by_cases hj0 : j = 0
          · subst hj0
            have hvu : v = u := hLj.symm.trans hL0
            rw [hvu, if_pos rfl]
            have hfilt : Finset.univ.filter (T'.arc u) =
                (Finset.univ.filter (T.arc u)).erase L[1] := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T']
              have hno_in : ¬ onPath y u := by
                rintro ⟨i, hi, _, hiu⟩
                have := hidx_uniq (i + 1) hi (hiu.trans hvu.symm)
                omega
              have hon_iff : onPath u y ↔ y = L[1] := by
                constructor
                · rintro ⟨i, hi, hiu, rfl⟩
                  have hi0 : i = 0 := hidx_uniq i (by omega) (hiu.trans hvu.symm)
                  subst hi0; rfl
                · rintro rfl; exact ⟨0, by omega, hL0, rfl⟩
              rw [if_neg hno_in, hon_iff]
              split_ifs with hy
              · simp [hy]
              · simp [hy]
            have hmem1 : L[1] ∈ Finset.univ.filter (T.arc u) := by
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hL0 ▸ hLadj 0 (by omega)⟩
            have hcard_eq : deg T' u = ((Finset.univ.filter (T.arc u)).erase L[1]).card := by
              dsimp only [deg]
              convert congrArg Finset.card hfilt
            rw [hcard_eq, Finset.card_erase_of_mem hmem1]
            rfl
          · by_cases hjend : j = L.length - 1
            · subst hjend
              have hvw : v = w := hLj.symm.trans hLend
              rw [hvw, if_neg huw.symm, if_pos rfl]
              have hfilt : Finset.univ.filter (T'.arc w) =
                  insert L[L.length - 2] (Finset.univ.filter (T.arc w)) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, T']
                have hno_out : ¬ onPath w y := by
                  rintro ⟨i, hi, hiw, _⟩
                  have := hidx_uniq i (by omega) (hiw.trans hvw.symm)
                  omega
                have hon_iff : onPath y w ↔ y = L[L.length - 2] := by
                  constructor
                  · rintro ⟨i, hi, rfl, hiw⟩
                    have := hidx_uniq (i + 1) hi (hiw.trans hvw.symm)
                    congr 1; omega
                  · rintro rfl
                    refine ⟨L.length - 2, by omega, rfl, ?_⟩
                    have : L.length - 2 + 1 = L.length - 1 := by omega
                    simp only [this, hLend]
                rw [if_neg hno_out, hon_iff]
                split_ifs with hy
                · simp [hy]
                · simp [hy]
              have hnotmem : L[L.length - 2] ∉ Finset.univ.filter (T.arc w) := by
                rw [Finset.mem_filter]
                rintro ⟨_, hwy⟩
                have harc : T.arc L[L.length - 2] w := by
                  have h := hLadj (L.length - 2) (by omega)
                  have heq : L.length - 2 + 1 = L.length - 1 := by omega
                  simp only [heq, hLend] at h
                  exact h
                have hne : L[L.length - 2] ≠ w := fun h => T.loopless w (by simpa [h] using harc)
                exact ((T.orientation _ _ hne).mp harc) hwy
              have hcard_eq : deg T' w =
                  (insert L[L.length - 2] (Finset.univ.filter (T.arc w))).card := by
                dsimp only [deg]
                convert congrArg Finset.card hfilt
              rw [hcard_eq, Finset.card_insert_of_notMem hnotmem]
              rfl
            · have hj1 : j + 1 < L.length := by omega
              have hvu : v ≠ u := fun h => hj0 (hidx_uniq 0 (by omega) (hL0.trans h.symm)).symm
              have hvw : v ≠ w := fun h => hjend (hidx_uniq (L.length - 1) (by omega) (hLend.trans h.symm)).symm
              rw [if_neg hvu, if_neg hvw]
              have hfilt : Finset.univ.filter (T'.arc v) =
                  insert L[j - 1] ((Finset.univ.filter (T.arc v)).erase L[j + 1]) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_erase, T']
                have hon_out : onPath v y ↔ y = L[j + 1] := by
                  constructor
                  · rintro ⟨i, hi, hiv, rfl⟩
                    have hij := hidx_uniq i (by omega) hiv
                    subst hij; rfl
                  · rintro rfl; exact ⟨j, by omega, hLj, rfl⟩
                have hon_in : onPath y v ↔ y = L[j - 1] := by
                  constructor
                  · rintro ⟨i, hi, rfl, hiv⟩
                    have hij := hidx_uniq (i + 1) hi hiv
                    congr 1; omega
                  · rintro rfl
                    refine ⟨j - 1, by omega, rfl, ?_⟩
                    have : j - 1 + 1 = j := by omega
                    simp only [this, hLj]
                have hprev_ne_next : L[j - 1] ≠ L[j + 1] := fun h => by
                  have hfeq := (List.nodup_iff_injective_getElem.mp hLnodup)
                    (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, hj1⟩) h
                  have hveq : j - 1 = j + 1 := congrArg Fin.val hfeq
                  omega
                rw [hon_out, hon_in]
                by_cases hy1 : y = L[j + 1]
                · subst hy1
                  rw [if_pos rfl]
                  simp [hprev_ne_next.symm]
                · rw [if_neg hy1]
                  by_cases hy2 : y = L[j - 1]
                  · subst hy2; simp
                  · simp [hy1, hy2]
              have hmem_next : L[j + 1] ∈ Finset.univ.filter (T.arc v) := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hLj ▸ hLadj j hj1⟩
              have hnotmem_prev : L[j - 1] ∉ (Finset.univ.filter (T.arc v)).erase L[j + 1] := by
                intro h
                have hvprev : T.arc v L[j - 1] := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
                have harc : T.arc L[j - 1] v := by
                  have h' := hLadj (j - 1) (by omega)
                  have heq : j - 1 + 1 = j := by omega
                  simp only [heq, hLj] at h'
                  exact h'
                have hne : L[j - 1] ≠ v := fun h => T.loopless v (h ▸ harc)
                exact ((T.orientation _ _ hne).mp harc) hvprev
              have hpos : 0 < (Finset.univ.filter (T.arc v)).card :=
                Finset.card_pos.mpr ⟨L[j + 1], hmem_next⟩
              have hcard_eq : deg T' v =
                  (insert L[j - 1] ((Finset.univ.filter (T.arc v)).erase L[j + 1])).card := by
                dsimp only [deg]
                convert congrArg Finset.card hfilt
              rw [hcard_eq, Finset.card_insert_of_notMem hnotmem_prev,
                Finset.card_erase_of_mem hmem_next]
              dsimp only [deg]
              omega
        · have hvu : v ≠ u := fun h => hvL (h ▸ hL0 ▸ List.getElem_mem (by omega))
          have hvw : v ≠ w := fun h => hvL (h ▸ hLend ▸ List.getElem_mem (by omega))
          rw [if_neg hvu, if_neg hvw]
          dsimp only [deg]
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T']
          have hno1 : ¬ onPath v y := by rintro ⟨i, hi, rfl, _⟩; exact hvL (List.getElem_mem (by omega))
          have hno2 : ¬ onPath y v := by rintro ⟨i, hi, _, rfl⟩; exact hvL (List.getElem_mem hi)
          simp [hno1, hno2]
      have hdist_lt : dist T' < dist T := by
        have hterm : ∀ v : Fin n,
            Int.natAbs ((deg T' v : ℤ) - ((t v).1 : ℤ)) +
              (if v = u then 1 else 0) + (if v = w then 1 else 0) =
            Int.natAbs ((deg T v : ℤ) - ((t v).1 : ℤ)) := by
          intro v
          rw [hdeg_T' v]
          by_cases hvu : v = u
          · subst hvu
            rw [if_pos rfl, if_pos rfl, if_neg huw]
            omega
          · by_cases hvw : v = w
            · subst hvw
              rw [if_neg huw.symm, if_pos rfl, if_neg huw.symm, if_pos rfl]
              omega
            · rw [if_neg hvu, if_neg hvw, if_neg hvu, if_neg hvw]
              omega
        have hsum_eq : dist T' + 2 = dist T := by
          have := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hterm v)
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
          dsimp only [dist]
          omega
        omega
      exact not_lt_of_ge (hleast T') hdist_lt
  have hdeg_eq : ∀ i : Fin n, deg T i = (t i).1 := by
    intro i
    have h0 : Int.natAbs ((deg T i : ℤ) - ((t i).1 : ℤ)) = 0 := by
      have hle : Int.natAbs ((deg T i : ℤ) - ((t i).1 : ℤ)) ≤ dist T := by
        dsimp only [dist]
        exact Finset.single_le_sum (f := fun j => Int.natAbs ((deg T j : ℤ) - ((t j).1 : ℤ)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    omega
  refine ⟨T, ?_⟩
  unfold score
  congr 1
  funext i
  exact hdeg_eq i

/-! ### Section 5: Injectivity of multiset map on monotone sequences and final bound -/

private lemma monotone_eq_of_map_eq {n : ℕ} {t1 t2 : Fin n → Fin n}
    (h1 : Monotone t1) (h2 : Monotone t2)
    (heq : Finset.univ.val.map (fun i => (t1 i).1) = Finset.univ.val.map (fun i => (t2 i).1)) :
    t1 = t2 := by
  funext i
  apply Fin.ext
  by_contra hne
  wlog hlt : (t1 i).1 < (t2 i).1 generalizing t1 t2
  · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
  have hcount : ∀ x : ℕ, (Finset.univ.filter fun j : Fin n => (t1 j).1 < x).card =
      (Finset.univ.filter fun j : Fin n => (t2 j).1 < x).card := by
    intro x
    have h1' : (Finset.univ.filter fun j : Fin n => (t1 j).1 < x).card =
        ((Finset.univ.val.map (fun j => (t1 j).1)).filter (· < x)).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    have h2' : (Finset.univ.filter fun j : Fin n => (t2 j).1 < x).card =
        ((Finset.univ.val.map (fun j => (t2 j).1)).filter (· < x)).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    rw [h1', h2', heq]
  let x := (t2 i).1
  have hsub1 : (Finset.univ.filter fun j : Fin n => j.1 < i.1 + 1) ⊆
      Finset.univ.filter fun j : Fin n => (t1 j).1 < x := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (t1 j).1 ≤ (t1 i).1 := h1 (Fin.mk_le_mk.mpr (by omega))
    omega
  have hsub2 : (Finset.univ.filter fun j : Fin n => (t2 j).1 < x) ⊆
      Finset.univ.filter fun j : Fin n => j.1 < i.1 := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hle : (t2 i).1 ≤ (t2 j).1 := h2 (Fin.mk_le_mk.mpr (by omega))
    omega
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  rw [card_fin_filter_lt n (i.1 + 1) (by omega)] at hc1
  rw [card_fin_filter_lt n i.1 (by omega)] at hc2
  have := hcount x
  omega

private lemma finite_tournament (n : ℕ) : Finite (Tournament n) := by
  refine Finite.of_injective (fun T : Tournament n => T.arc) ?_
  intro T1 T2 h
  cases T1; cases T2; simp only [Tournament.mk.injEq]; exact h

private lemma card_landau_le_ncard_range (n : ℕ) :
    (Landau n).card ≤ (Set.range (score (n := n))).ncard := by
  have hfin : (Set.range (score (n := n))).Finite := by
    have : Finite (Tournament n) := finite_tournament n
    exact Set.finite_range _
  let φ : (Fin n → Fin n) → Multiset ℕ := fun t => Finset.univ.val.map (fun i => (t i).1)
  have hsub : (Landau n).image φ ⊆ hfin.toFinset := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [Set.Finite.mem_toFinset]
    exact landau_realizable (Finset.mem_filter.mp ht).2
  have hinj : Set.InjOn φ (Landau n : Set (Fin n → Fin n)) := by
    intro t1 ht1 t2 ht2 heq
    exact monotone_eq_of_map_eq (Finset.mem_filter.mp ht1).2.1 (Finset.mem_filter.mp ht2).2.1 heq
  calc (Landau n).card
      = ((Landau n).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
    _ = (Set.range (score (n := n))).ncard := by rw [Set.ncard_eq_toFinset_card _ hfin]

theorem h2_proof : OMA.R_arxiv_2009_06565_R1.H2 := by
  refine ⟨1 / 8, by norm_num, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hnat : 4 ^ n ≤ 8 * (Set.range (score (n := n))).ncard * n ^ 3 := by
    have h1 : 4 ^ (n - 1) ≤ (2 * (n - 1) + 1) * (2 * (n - 1)).choose (n - 1) :=
      four_pow_le_choose_mul (n - 1)
    have h2 : n * (EGZ0 n).card = (2 * n - 2).choose (n - 1) := card_egz0_mul n hn
    have h3 : (EGZ0 n).card ≤ (Landau n).card * n := card_egz0_le_landau_mul n hn
    have h4 : (Landau n).card ≤ (Set.range (score (n := n))).ncard := card_landau_le_ncard_range n
    have h4n : 4 ^ n = 4 * 4 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h2n : 2 * (n - 1) = 2 * n - 2 := by omega
    have h2n1 : 2 * (n - 1) + 1 ≤ 2 * n := by omega
    calc 4 ^ n
        = 4 * 4 ^ (n - 1) := h4n
      _ ≤ 4 * ((2 * (n - 1) + 1) * (2 * (n - 1)).choose (n - 1)) := Nat.mul_le_mul_left 4 h1
      _ = 4 * (2 * (n - 1) + 1) * (2 * n - 2).choose (n - 1) := by rw [h2n, mul_assoc]
      _ = 4 * (2 * (n - 1) + 1) * (n * (EGZ0 n).card) := by rw [h2]
      _ ≤ 4 * (2 * n) * (n * ((Landau n).card * n)) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2n1) (Nat.mul_le_mul_left n h3)
      _ ≤ 4 * (2 * n) * (n * ((Set.range (score (n := n))).ncard * n)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n (Nat.mul_le_mul_right n h4))
      _ = 8 * (Set.range (score (n := n))).ncard * n ^ 3 := by ring
  have hreal : ((4 ^ n : ℕ) : ℝ) ≤ ((8 * (Set.range (score (n := n))).ncard * n ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

end

end Arxiv2009H2Proof

theorem OMA.solution : OMA.R_arxiv_2009_06565_R1.H2 :=
  Arxiv2009H2Proof.h2_proof
