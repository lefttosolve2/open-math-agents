import OMAStatements.S_arxiv_2608_21507
import Mathlib

/-!
# Proof of `arxiv-2608.21507` (Theorem 1.3)

Establishes all five properties of the Cartesian square `productPolytope = Q ×ˢ Q` where
`Q ⊆ ℝ^30 × ℝ` is the lifted edge polytope of the 30-cycle `C_30` with edge 0 lifted by 332:
1. `Module.finrank ℝ (affineSpan ℝ productPolytope).direction = 58` (since `dim Q = 29`).
2. `(Set.extremePoints ℝ productPolytope).ncard = 3600` (all `60` generators of `Q` are extreme).
3. `HasDecomposition k` for all `k ≥ 332` (unit-prism height intervals overlap once `k ≥ 332`).
4. `¬ HasDecomposition 15` (witness `((1,...,1), 166)` lies in `15 • Q`, while every lattice
   point of `Q` has height in `{0, 1, 332, 333}`).
5. Exact Ehrhart formula `|k • Q ∩ ℤ^31| = (k + 1) * C(k + 29, 29) + (331 - k) * C(k + 14, 29)`
   (second term `0` for `k < 15`), giving `h*(26) < h*(25)` and `h*(26) < h*(27)`.
-/

namespace OMA.P_arxiv_2608_21507

open OMA.S_arxiv_2608_21507 Finset
open scoped BigOperators

private abbrev EvenIdx : Finset (Fin 30) := univ.filter fun i : Fin 30 => i.val % 2 = 0
private abbrev OddIdx : Finset (Fin 30) := univ.filter fun i : Fin 30 => i.val % 2 = 1

private lemma evenIdx_nonempty : EvenIdx.Nonempty := ⟨0, by decide⟩
private lemma oddIdx_nonempty : OddIdx.Nonempty := ⟨1, by decide⟩

private lemma evenIdx_card : EvenIdx.card = 15 := by decide
private lemma oddIdx_card : OddIdx.card = 15 := by decide

private lemma evenIdx_union_oddIdx : EvenIdx ∪ OddIdx = Finset.univ := by decide
private lemma oddIdx_union_evenIdx : OddIdx ∪ EvenIdx = Finset.univ := by decide
private lemma evenIdx_disjoint_oddIdx : Disjoint EvenIdx OddIdx := by decide
private lemma oddIdx_disjoint_evenIdx : Disjoint OddIdx EvenIdx := by decide

private lemma fin30_add_one_mod2 (i : Fin 30) : (i + 1).val % 2 = 1 - i.val % 2 := by
  rcases i with ⟨v, hv⟩
  change (v + 1) % 30 % 2 = 1 - v % 2
  omega

private lemma fin30_sub_one_mod2 (i : Fin 30) : (i - 1).val % 2 = 1 - i.val % 2 := by
  rcases i with ⟨v, hv⟩
  have h : (⟨v, hv⟩ - (1 : Fin 30)).val = (30 - 1 + v) % 30 := by
    simp [Fin.sub_def]
  rw [h]; dsimp; omega

private lemma fin30_ne_add_one (i : Fin 30) : i ≠ i + 1 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = (i.val + 1) % 30 at hv
  omega

private lemma generator_coord (i k : Fin 30) (j : Fin 2) :
    (generator i j).1 k = (if k = i then (1 : ℝ) else 0) + (if k = i + 1 then 1 else 0) := rfl

private lemma generator_height (i : Fin 30) (j : Fin 2) :
    (generator i j).2 = (if i = 0 then (332 : ℝ) else 0) + (j.val : ℝ) := rfl

private lemma generator_sum_even (i : Fin 30) (j : Fin 2) :
    ∑ k ∈ EvenIdx, (generator i j).1 k = 1 := by
  simp only [generator_coord, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hmod := fin30_add_one_mod2 i
  simp only [EvenIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h, hmod]

private lemma generator_sum_odd (i : Fin 30) (j : Fin 2) :
    ∑ k ∈ OddIdx, (generator i j).1 k = 1 := by
  simp only [generator_coord, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hmod := fin30_add_one_mod2 i
  simp only [OddIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h, hmod]

private lemma generator_pair_sum_self (i : Fin 30) (j : Fin 2) :
    (generator i j).1 i + (generator i j).1 (i + 1) = 2 := by
  have hne := fin30_ne_add_one i
  simp [generator_coord, hne, hne.symm]
  norm_num

private lemma generator_pair_sum_ne (i i' : Fin 30) (h : i' ≠ i) (j : Fin 2) :
    (generator i' j).1 i + (generator i' j).1 (i + 1) ≤ 1 := by
  have h1 : ¬ (i = i' + 1 ∧ i + 1 = i') := by
    rintro ⟨ha, hb⟩
    have h2 : (i + 1) + 1 = i := by rw [hb, ← ha]
    have hv := congrArg Fin.val h2
    change ((i.val + 1) % 30 + 1) % 30 = i.val at hv
    omega
  have hne_self := fin30_ne_add_one i
  have hne_self' := fin30_ne_add_one i'
  simp only [generator_coord]
  by_cases c1 : i = i'
  · exact (h c1.symm).elim
  · by_cases c2 : i = i' + 1
    · by_cases c3 : i + 1 = i'
      · exact (h1 ⟨c2, c3⟩).elim
      · by_cases c4 : i + 1 = i' + 1
        · exact (hne_self (c2.trans c4.symm)).elim
        · rw [if_neg c1, if_pos c2, if_neg c3, if_neg c4]; norm_num
    · by_cases c3 : i + 1 = i'
      · by_cases c4 : i + 1 = i' + 1
        · exact (hne_self' (c3.symm.trans c4)).elim
        · rw [if_neg c1, if_neg c2, if_pos c3, if_neg c4]; norm_num
      · by_cases c4 : i + 1 = i' + 1
        · have : i = i' := add_right_cancel c4
          exact (h this.symm).elim
        · rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]; norm_num

private lemma mem_Q_iff (x : SingleSpace) :
    x ∈ Q ↔ ∃ w : Fin 30 × Fin 2 → ℝ,
      (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧ (∑ p, w p • generator p.1 p.2 = x) := by
  have hset : {y | ∃ (i : Fin 30) (j : Fin 2), y = generator i j} =
      Set.range (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
    ext y; simp [Prod.exists, eq_comm]
  rw [Q, hset, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨fun p => if p ∈ s then w p else 0, ?_, ?_, ?_⟩
    · intro p; dsimp; split_ifs with hp
      · exact hw0 p hp
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨Finset.univ, w, fun p _ => hw0 p, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]

private lemma Q_nonempty : Q.Nonempty :=
  ⟨generator 0 0, subset_convexHull ℝ _ ⟨0, 0, rfl⟩⟩

private lemma generator_mem_Q (i : Fin 30) (j : Fin 2) : generator i j ∈ Q :=
  subset_convexHull ℝ _ ⟨i, j, rfl⟩

/-! ### Part 1: Affine dimension of `productPolytope` is 58 -/

private lemma finrank_Q : Module.finrank ℝ (affineSpan ℝ Q).direction = 29 := by
  let W : Submodule ℝ SingleSpace :=
    { carrier := {v | (∑ k ∈ EvenIdx, v.1 k = 0) ∧ (∑ k ∈ OddIdx, v.1 k = 0)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        constructor <;> simp [Finset.sum_add_distrib, ha.1, ha.2, hb.1, hb.2]
      smul_mem' := fun c {a} ha => by
        constructor <;> simp [← Finset.mul_sum, ha.1, ha.2] }
  have hle : (affineSpan ℝ Q).direction ≤ W := by
    rw [Q, affineSpan_convexHull, direction_affineSpan]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    rcases hx with ⟨i, j, rfl⟩
    rcases hy with ⟨i', j', rfl⟩
    change (∑ k ∈ EvenIdx, (generator i j - generator i' j').1 k = 0) ∧
      (∑ k ∈ OddIdx, (generator i j - generator i' j').1 k = 0)
    constructor
    · simp only [Prod.fst_sub, Pi.sub_apply, Finset.sum_sub_distrib, generator_sum_even, sub_self]
    · simp only [Prod.fst_sub, Pi.sub_apply, Finset.sum_sub_distrib, generator_sum_odd, sub_self]
  have hfinW : Module.finrank ℝ W = 29 := by
    let φ : SingleSpace →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (∑ k ∈ EvenIdx, v.1 k, ∑ k ∈ OddIdx, v.1 k)
        map_add' := fun a b => by ext <;> simp [Finset.sum_add_distrib]
        map_smul' := fun c a => by ext <;> simp [← Finset.mul_sum] }
    have hker : LinearMap.ker φ = W := by
      ext v; simp [φ, W, Prod.ext_iff]
    have hsurj : Function.Surjective φ := by
      rintro ⟨a, b⟩
      refine ⟨(fun k => if k = 0 then a else if k = 1 then b else 0, 0), ?_⟩
      ext
      · dsimp [φ]
        rw [Finset.sum_eq_single (0 : Fin 30)]
        · simp
        · intro k hk hne0
          have hne1 : k ≠ 1 := by
            intro h1; subst h1
            have := (Finset.mem_filter.mp hk).2; simp at this
          simp [hne0, hne1]
        · intro h; exact (h (by decide)).elim
      · dsimp [φ]
        rw [Finset.sum_eq_single (1 : Fin 30)]
        · simp
        · intro k hk hne1
          have hne0 : k ≠ 0 := by
            intro h0; subst h0
            have := (Finset.mem_filter.mp hk).2; simp at this
          simp [hne0, hne1]
        · intro h; exact (h (by decide)).elim
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, hker] at hrn
    have hdim_dom : Module.finrank ℝ SingleSpace = 31 := by
      simp [SingleSpace, Module.finrank_prod, Module.finrank_pi]
    have hdim_cod : Module.finrank ℝ (⊤ : Submodule ℝ (ℝ × ℝ)) = 2 := by
      simp [finrank_top, Module.finrank_prod]
    omega
  have hupper : Module.finrank ℝ (affineSpan ℝ Q).direction ≤ 29 := by
    rw [← hfinW]
    exact Submodule.finrank_mono hle
  let b : Fin 29 → SingleSpace := fun m =>
    if hm : m.val < 28 then
      generator ⟨m.val + 1, by omega⟩ 0 - generator 0 0
    else
      generator 0 1 - generator 0 0
  have hb_mem : ∀ m : Fin 29, b m ∈ (affineSpan ℝ Q).direction := by
    intro m
    dsimp only [b]
    split_ifs
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (generator_mem_Q _ _))
        (subset_affineSpan ℝ _ (generator_mem_Q 0 0))
    · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (generator_mem_Q 0 1))
        (subset_affineSpan ℝ _ (generator_mem_Q 0 0))
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero_coord : ∀ k : Fin 30, ∑ m : Fin 29, c m * (b m).1 k = 0 := by
      intro k
      have := congrArg (fun x : SingleSpace => x.1 k) hc
      simpa [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] using this
    have hzero_h : ∑ m : Fin 29, c m * (b m).2 = 0 := by
      have := congrArg Prod.snd hc
      simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
    have hb28_fst : ∀ k : Fin 30, (b ⟨28, by decide⟩).1 k = 0 := by
      intro k; simp [b, generator]
    have hbm_fst_ge2 : ∀ (m : Fin 29) (k : Fin 30), m.val < 28 → 2 ≤ k.val →
        (b m).1 k = (if k.val = m.val + 1 then (1 : ℝ) else 0) +
          (if k.val = m.val + 2 then (1 : ℝ) else 0) := by
      intro m k hm hk
      have hk0 : k ≠ 0 := by intro h; rw [h] at hk; simp at hk
      have hk1 : k ≠ (0 : Fin 30) + 1 := by intro h; rw [h] at hk; simp at hk
      simp only [b, hm, ↓reduceDIte, Prod.fst_sub, Pi.sub_apply, generator_coord, hk0, hk1,
        ↓reduceIte, add_zero, sub_zero]
      have h1 : (k = (⟨m.val + 1, by omega⟩ : Fin 30)) ↔ k.val = m.val + 1 := by
        simp [Fin.ext_iff]
      have h2 : (k = (⟨m.val + 1, by omega⟩ : Fin 30) + 1) ↔ k.val = m.val + 2 := by
        simp only [Fin.ext_iff, Fin.val_add, Fin.val_one]
        have : (m.val + 1 + 1) % 30 = m.val + 2 := Nat.mod_eq_of_lt (by omega)
        rw [this]
      simp [h1, h2]
    have hc_lt28 : ∀ d : ℕ, d < 28 → c ⟨27 - d, by omega⟩ = 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        have h29 := hzero_coord ⟨29, by decide⟩
        have hsum : ∑ m : Fin 29, c m * (b m).1 ⟨29, by decide⟩ = c ⟨27, by decide⟩ := by
          rw [Finset.sum_eq_single ⟨27, by decide⟩]
          · rw [hbm_fst_ge2 ⟨27, by decide⟩ ⟨29, by decide⟩ (by decide) (by decide)]
            norm_num
          · intro m _ hne
            have hmlt := m.isLt
            by_cases hm : m.val < 28
            · rw [hbm_fst_ge2 m ⟨29, by decide⟩ hm (by decide)]
              have hm27 : m.val ≠ 27 := fun h => hne (Fin.ext h)
              have : 29 ≠ m.val + 1 := by omega
              have : 29 ≠ m.val + 2 := by omega
              simp [*]
            · have hm28 : m = ⟨28, by decide⟩ := Fin.ext (by dsimp; omega)
              rw [hm28, hb28_fst]; ring
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum] at h29
        exact h29
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let k : Fin 30 := ⟨28 - d, by omega⟩
        have hk := hzero_coord k
        have hsum : ∑ m : Fin 29, c m * (b m).1 k =
            c ⟨27 - (d + 1), by omega⟩ + c ⟨27 - d, by omega⟩ := by
          let m1 : Fin 29 := ⟨27 - (d + 1), by omega⟩
          let m2 : Fin 29 := ⟨27 - d, by omega⟩
          have hm12 : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m1)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm12.symm, Finset.mem_univ m2⟩)]
          have hv1 : (b m1).1 k = 1 := by
            rw [hbm_fst_ge2 m1 k (by dsimp [m1]; omega) (by dsimp [k]; omega)]
            dsimp [m1, k]
            have hne1 : 28 - d ≠ 27 - (d + 1) + 1 := by omega
            have heq2 : 28 - d = 27 - (d + 1) + 2 := by omega
            simp [hne1, heq2]
          have hv2 : (b m2).1 k = 1 := by
            rw [hbm_fst_ge2 m2 k (by dsimp [m2]; omega) (by dsimp [k]; omega)]
            dsimp [m2, k]
            have heq1 : 28 - d = 27 - d + 1 := by omega
            have hne2 : 28 - d ≠ 27 - d + 2 := by omega
            simp [heq1, hne2]
          have hrest : ∑ m ∈ (Finset.univ.erase m1).erase m2, c m * (b m).1 k = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmlt := m.isLt
            have hne2 : m ≠ m2 := (Finset.mem_erase.mp hm).1
            have hne1 : m ≠ m1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            by_cases hlt : m.val < 28
            · rw [hbm_fst_ge2 m k hlt (by dsimp [k]; omega)]
              have ha : k.val ≠ m.val + 1 := by
                intro h; apply hne2; apply Fin.ext; dsimp [k, m2] at h ⊢; omega
              have hb : k.val ≠ m.val + 2 := by
                intro h; apply hne1; apply Fin.ext; dsimp [k, m1] at h ⊢; omega
              simp [ha, hb]
            · have hm28 : m = ⟨28, by decide⟩ := Fin.ext (by dsimp; omega)
              rw [hm28, hb28_fst]; ring
          rw [hv1, hv2, hrest]; ring
        rw [hsum, hprev, add_zero] at hk
        exact hk
    have hc_all_lt : ∀ m : Fin 29, m.val < 28 → c m = 0 := by
      intro m hm
      have h := hc_lt28 (27 - m.val) (by omega)
      convert h using 2
      ext; dsimp; omega
    have hc28 : c ⟨28, by decide⟩ = 0 := by
      rw [Finset.sum_eq_single ⟨28, by decide⟩] at hzero_h
      · have hval : (b ⟨28, by decide⟩).2 = 1 := by simp [b, generator]
        rw [hval, mul_one] at hzero_h; exact hzero_h
      · intro m _ hne
        have hmlt := m.isLt
        have hm : m.val < 28 := by
          have : m.val ≠ 28 := fun h => hne (Fin.ext h)
          omega
        rw [hc_all_lt m hm, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro m
    have hmlt := m.isLt
    by_cases hm : m.val < 28
    · exact hc_all_lt m hm
    · have : m = ⟨28, by decide⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hc28
  have hlower : 29 ≤ Module.finrank ℝ (affineSpan ℝ Q).direction := by
    let bSub : Fin 29 → (affineSpan ℝ Q).direction := fun m => ⟨b m, hb_mem m⟩
    have hliSub : LinearIndependent ℝ bSub :=
      LinearIndependent.of_comp (affineSpan ℝ Q).direction.subtype hb_li
    simpa using hliSub.fintype_card_le_finrank
  omega

private lemma part1_finrank : Module.finrank ℝ (affineSpan ℝ productPolytope).direction = 58 := by
  have hdir : (affineSpan ℝ productPolytope).direction =
      (affineSpan ℝ Q).direction.prod (affineSpan ℝ Q).direction := by
    rw [productPolytope, direction_affineSpan, direction_affineSpan]
    obtain ⟨q₀, hq₀⟩ := Q_nonempty
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro ⟨u, v⟩ ⟨⟨x1, y1⟩, ⟨hx1, hy1⟩, ⟨x2, y2⟩, ⟨hx2, hy2⟩, h⟩
      have hu : u = x1 -ᵥ x2 := (congrArg Prod.fst h).symm
      have hv : v = y1 -ᵥ y2 := (congrArg Prod.snd h).symm
      exact ⟨Submodule.subset_span ⟨x1, hx1, x2, hx2, hu.symm⟩,
        Submodule.subset_span ⟨y1, hy1, y2, hy2, hv.symm⟩⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hu0 : (u, (0 : SingleSpace)) ∈ Submodule.span ℝ ((Q ×ˢ Q) -ᵥ (Q ×ˢ Q)) := by
        refine Submodule.span_induction (p := fun w _ => (w, (0 : SingleSpace)) ∈
            Submodule.span ℝ ((Q ×ˢ Q) -ᵥ (Q ×ˢ Q))) ?_ ?_ ?_ ?_ hu
        · rintro w ⟨x1, hx1, x2, hx2, rfl⟩
          refine Submodule.subset_span ⟨(x1, q₀), ⟨hx1, hq₀⟩, (x2, q₀), ⟨hx2, hq₀⟩, ?_⟩
          ext <;> simp [vsub_eq_sub]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          simpa using Submodule.add_mem _ hx hy
        · intro a x _ hx
          simpa using Submodule.smul_mem _ a hx
      have h0v : ((0 : SingleSpace), v) ∈ Submodule.span ℝ ((Q ×ˢ Q) -ᵥ (Q ×ˢ Q)) := by
        refine Submodule.span_induction (p := fun w _ => ((0 : SingleSpace), w) ∈
            Submodule.span ℝ ((Q ×ˢ Q) -ᵥ (Q ×ˢ Q))) ?_ ?_ ?_ ?_ hv
        · rintro w ⟨y1, hy1, y2, hy2, rfl⟩
          refine Submodule.subset_span ⟨(q₀, y1), ⟨hq₀, hy1⟩, (q₀, y2), ⟨hq₀, hy2⟩, ?_⟩
          ext <;> simp [vsub_eq_sub]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          simpa using Submodule.add_mem _ hx hy
        · intro a x _ hx
          simpa using Submodule.smul_mem _ a hx
      have hsum : (u, v) = (u, (0 : SingleSpace)) + ((0 : SingleSpace), v) := by
        ext <;> simp
      rw [hsum]
      exact Submodule.add_mem _ hu0 h0v
  rw [hdir]
  let e : ((affineSpan ℝ Q).direction.prod (affineSpan ℝ Q).direction) ≃ₗ[ℝ]
      ((affineSpan ℝ Q).direction × (affineSpan ℝ Q).direction) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, finrank_Q]

/-! ### Part 2: Extreme points of `productPolytope` have cardinality 3600 -/

private lemma generator_injective :
    Function.Injective (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
  dsimp only at heq
  have hi : i1 = i2 := by
    by_contra hne
    have h1 := generator_pair_sum_self i1 j1
    have h2 := generator_pair_sum_ne i1 i2 (Ne.symm hne) j2
    rw [← heq] at h2
    linarith
  subst hi
  have hj : j1 = j2 := by
    have h2 := congrArg Prod.snd heq
    simp only [generator_height, add_right_inj] at h2
    exact Fin.ext (Nat.cast_injective h2)
  subst hj
  rfl

private lemma mem_Q_pair_sum_le (x : SingleSpace) (hx : x ∈ Q) (i : Fin 30) :
    x.1 i + x.1 (i + 1) ≤ 2 := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (mem_Q_iff x).mp hx
  have hsum : (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 i +
      (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 (i + 1) =
      ∑ p : Fin 30 × Fin 2, w p * ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1)) := by
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add]
  rw [hsum]
  calc ∑ p : Fin 30 × Fin 2, w p * ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1))
      ≤ ∑ p : Fin 30 × Fin 2, w p * 2 := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw0 p)
        by_cases hp : p.1 = i
        · subst hp; rw [generator_pair_sum_self]
        · linarith [generator_pair_sum_ne i p.1 hp p.2]
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma mem_Q_pair_sum_eq_two (x : SingleSpace) (hx : x ∈ Q) (i : Fin 30)
    (heq : x.1 i + x.1 (i + 1) = 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • generator i 0 + t • generator i 1 := by
  obtain ⟨w, hw0, hw1, rfl⟩ := (mem_Q_iff x).mp hx
  have hsum : ∑ p : Fin 30 × Fin 2, w p * (2 - ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1))) = 0 := by
    have h1 : (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 i +
        (∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 (i + 1) =
        ∑ p : Fin 30 × Fin 2, w p * ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1)) := by
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib, ← mul_add]
    have h2 : ∑ p : Fin 30 × Fin 2, w p * 2 = 2 := by rw [← Finset.sum_mul, hw1, one_mul]
    calc ∑ p : Fin 30 × Fin 2, w p * (2 - ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1)))
        = (∑ p, w p * 2) - (∑ p, w p * ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1))) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = 2 - 2 := by rw [h2, ← h1, heq]
      _ = 0 := sub_self 2
  have hzero : ∀ p : Fin 30 × Fin 2, p.1 ≠ i → w p = 0 := by
    intro p hp
    have hnn : ∀ q ∈ (Finset.univ : Finset (Fin 30 × Fin 2)),
        0 ≤ w q * (2 - ((generator q.1 q.2).1 i + (generator q.1 q.2).1 (i + 1))) := by
      intro q _
      refine mul_nonneg (hw0 q) ?_
      by_cases hq : q.1 = i
      · subst hq; rw [generator_pair_sum_self]; norm_num
      · linarith [generator_pair_sum_ne i q.1 hq q.2]
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum p (Finset.mem_univ p)
    have hpos : 0 < 2 - ((generator p.1 p.2).1 i + (generator p.1 p.2).1 (i + 1)) := by
      linarith [generator_pair_sum_ne i p.1 hp p.2]
    exact (mul_eq_zero.mp hp0).resolve_right hpos.ne'
  have hsum_w : w (i, 0) + w (i, 1) = 1 := by
    rw [← hw1, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single i]
    · exact Fin.sum_univ_two (fun j => w (i, j))
    · intro i' _ hi'
      rw [Fin.sum_univ_two, hzero (i', 0) hi', hzero (i', 1) hi', add_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨w (i, 1), hw0 (i, 1), by linarith [hw0 (i, 0)], ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fin.sum_univ_two (fun j => w (i, j) • generator i j)]
    have h0 : w (i, 0) = 1 - w (i, 1) := by linarith
    rw [h0]
  · intro i' _ hi'
    rw [Fin.sum_univ_two (fun j => w (i', j) • generator i' j),
      hzero (i', 0) hi', hzero (i', 1) hi', zero_smul, zero_smul, add_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma extremePoints_Q :
    Set.extremePoints ℝ Q = Set.range (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
  apply Set.Subset.antisymm
  · have hset : {x | ∃ (i : Fin 30) (j : Fin 2), x = generator i j} =
        Set.range (fun p : Fin 30 × Fin 2 => generator p.1 p.2) := by
      ext y; simp [Prod.exists, eq_comm]
    rw [Q, hset]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨generator_mem_Q i j, ?_⟩
    intro x hx y hy hmem
    rw [openSegment_eq_image] at hmem
    obtain ⟨a, ⟨ha0, ha1⟩, hab⟩ := hmem
    have hpx := mem_Q_pair_sum_le x hx i
    have hpy := mem_Q_pair_sum_le y hy i
    have hcomb : (1 - a) * (x.1 i + x.1 (i + 1)) + a * (y.1 i + y.1 (i + 1)) = 2 := by
      have h1 := congrArg (fun v : SingleSpace => v.1 i) hab
      have h2 := congrArg (fun v : SingleSpace => v.1 (i + 1)) hab
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      linarith [generator_pair_sum_self i j]
    have hx2 : x.1 i + x.1 (i + 1) = 2 := by nlinarith
    have hy2 : y.1 i + y.1 (i + 1) = 2 := by nlinarith
    obtain ⟨tx, htx0, htx1, rfl⟩ := mem_Q_pair_sum_eq_two x hx i hx2
    obtain ⟨ty, hty0, hty1, rfl⟩ := mem_Q_pair_sum_eq_two y hy i hy2
    have h2 := congrArg Prod.snd hab
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, generator_height, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at h2
    have h2' : (1 - a) * tx + a * ty = (j.val : ℝ) := by
      by_cases hi0 : i = 0 <;> simp [hi0] at h2 <;> linarith
    have htx_eq : tx = (j.val : ℝ) := by
      fin_cases j <;> simp at h2' ⊢ <;> nlinarith
    have hty_eq : ty = (j.val : ℝ) := by
      fin_cases j <;> simp at h2' ⊢ <;> nlinarith
    subst htx_eq; subst hty_eq
    fin_cases j <;> simp

private lemma extremePoints_prod (A B : Set SingleSpace) :
    Set.extremePoints ℝ (A ×ˢ B) = (Set.extremePoints ℝ A) ×ˢ (Set.extremePoints ℝ B) := by
  ext ⟨x, y⟩
  simp only [Set.mem_prod, mem_extremePoints]
  constructor
  · rintro ⟨⟨hxA, hyB⟩, h⟩
    refine ⟨⟨hxA, fun x1 hx1 x2 hx2 hseg => ?_⟩, ⟨hyB, fun y1 hy1 y2 hy2 hseg => ?_⟩⟩
    · rw [openSegment_eq_image] at hseg
      obtain ⟨t, ht, htx⟩ := hseg
      have hpair : (x, y) ∈ openSegment ℝ (x1, y) (x2, y) := by
        rw [openSegment_eq_image]
        refine ⟨t, ht, Prod.ext htx ?_⟩
        simp only [Prod.snd_add, Prod.smul_snd]
        rw [← add_smul, sub_add_cancel, one_smul]
      have ⟨h1, h2⟩ := h (x1, y) ⟨hx1, hyB⟩ (x2, y) ⟨hx2, hyB⟩ hpair
      exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    · rw [openSegment_eq_image] at hseg
      obtain ⟨t, ht, hty⟩ := hseg
      have hpair : (x, y) ∈ openSegment ℝ (x, y1) (x, y2) := by
        rw [openSegment_eq_image]
        refine ⟨t, ht, Prod.ext ?_ hty⟩
        simp only [Prod.fst_add, Prod.smul_fst]
        rw [← add_smul, sub_add_cancel, one_smul]
      have ⟨h1, h2⟩ := h (x, y1) ⟨hxA, hy1⟩ (x, y2) ⟨hxA, hy2⟩ hpair
      exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  · rintro ⟨⟨hxA, hxE⟩, ⟨hyB, hyE⟩⟩
    refine ⟨⟨hxA, hyB⟩, fun p1 hp1 p2 hp2 hseg => ?_⟩
    rw [openSegment_eq_image] at hseg
    obtain ⟨t, ht, htp⟩ := hseg
    have hxseg : x ∈ openSegment ℝ p1.1 p2.1 :=
      openSegment_eq_image ℝ p1.1 p2.1 ▸ ⟨t, ht, congrArg Prod.fst htp⟩
    have hyseg : y ∈ openSegment ℝ p1.2 p2.2 :=
      openSegment_eq_image ℝ p1.2 p2.2 ▸ ⟨t, ht, congrArg Prod.snd htp⟩
    have ⟨hx1, hx2⟩ := hxE p1.1 hp1.1 p2.1 hp2.1 hxseg
    have ⟨hy1, hy2⟩ := hyE p1.2 hp1.2 p2.2 hp2.2 hyseg
    exact ⟨Prod.ext hx1 hy1, Prod.ext hx2 hy2⟩

private lemma part2_extremePoints : (Set.extremePoints ℝ productPolytope).ncard = 3600 := by
  rw [productPolytope, extremePoints_prod, extremePoints_Q, Set.ncard_prod]
  have hQcard : (Set.range (fun p : Fin 30 × Fin 2 => generator p.1 p.2)).ncard = 60 := by
    rw [Set.ncard_range_of_injective generator_injective]
    simp
  rw [hQcard]

/-! ### Exact lattice characterization of `k • Q` via alternating prefix sums -/

private def InDilateSingle (k : ℕ) (z : SingleLattice) : Prop :=
  ∃ x ∈ Q, (k : ℝ) • x = embedSingle z

private lemma inDilate_iff (k : ℕ) (z : LatticePoint) :
    InDilate k z ↔ InDilateSingle k z.1 ∧ InDilateSingle k z.2 := by
  constructor
  · rintro ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, h⟩
    exact ⟨⟨x1, hx1, congrArg Prod.fst h⟩, ⟨x2, hx2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩
    exact ⟨(x1, x2), ⟨hx1, hx2⟩, Prod.ext h1 h2⟩

private def altPref (v : Fin 30 → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => v ⟨(m + 1) % 30, Nat.mod_lt _ (by decide)⟩ - altPref v m

private lemma altPref_add_succ (v : Fin 30 → ℤ) (m : ℕ) :
    altPref v m + altPref v (m + 1) = v ⟨(m + 1) % 30, Nat.mod_lt _ (by decide)⟩ := by
  simp [altPref]

private lemma altPref_odd_sum (v : Fin 30 → ℤ) (m : ℕ) (hm : m ≤ 14) :
    altPref v (2 * m + 1) +
      ∑ j ∈ Finset.range m, v ⟨(2 * j + 2) % 30, Nat.mod_lt _ (by decide)⟩ =
      ∑ j ∈ Finset.range (m + 1), v ⟨(2 * j + 1) % 30, Nat.mod_lt _ (by decide)⟩ := by
  induction m with
  | zero => simp [altPref]
  | succ m ih =>
    have ihm := ih (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep1 : altPref v (2 * m + 2) = v ⟨(2 * m + 2) % 30, Nat.mod_lt _ (by decide)⟩ - altPref v (2 * m + 1) := rfl
    have heq3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [heq3]
    have hstep2 : altPref v (2 * m + 3) = v ⟨(2 * m + 3) % 30, Nat.mod_lt _ (by decide)⟩ - altPref v (2 * m + 2) := rfl
    rw [hstep2, hstep1]
    linarith

private lemma sum_evenIdx_eq (v : Fin 30 → ℤ) :
    ∑ k ∈ EvenIdx, v k =
      v 0 + ∑ j ∈ Finset.range 14, v ⟨(2 * j + 2) % 30, Nat.mod_lt _ (by decide)⟩ := by
  rw [← Finset.add_sum_erase _ _ (show (0 : Fin 30) ∈ EvenIdx by decide)]
  congr 1

private lemma sum_oddIdx_eq (v : Fin 30 → ℤ) :
    ∑ k ∈ OddIdx, v k =
      ∑ j ∈ Finset.range 15, v ⟨(2 * j + 1) % 30, Nat.mod_lt _ (by decide)⟩ := by
  refine Finset.sum_bij (fun k _ => k.val / 2) ?_ ?_ ?_ ?_
  · intro k hk
    have hlt := k.isLt
    exact Finset.mem_range.mpr (by omega)
  · intro k1 hk1 k2 hk2 h
    have ho1 : k1.val % 2 = 1 := (Finset.mem_filter.mp hk1).2
    have ho2 : k2.val % 2 = 1 := (Finset.mem_filter.mp hk2).2
    exact Fin.ext (by omega)
  · intro j hj
    have hjlt := Finset.mem_range.mp hj
    exact ⟨⟨2 * j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_mk]; omega⟩, by simp only [Fin.val_mk]; omega⟩
  · intro k hk
    have ho : k.val % 2 = 1 := (Finset.mem_filter.mp hk).2
    have hlt := k.isLt
    congr 1; ext; dsimp; omega

private lemma altPref_29 (v : Fin 30 → ℤ) :
    altPref v 29 = (∑ k ∈ OddIdx, v k) - (∑ k ∈ EvenIdx, v k) + v 0 := by
  have h1 := altPref_odd_sum v 14 (le_refl 14)
  rw [sum_oddIdx_eq v, sum_evenIdx_eq v]
  linarith

private lemma altPref_zero (m : ℕ) : altPref (0 : Fin 30 → ℤ) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altPref, ih]

private def lowBound (v : Fin 30 → ℤ) : ℤ :=
  EvenIdx.sup' evenIdx_nonempty fun i => -altPref v i.val

private def highBound (v : Fin 30 → ℤ) : ℤ :=
  OddIdx.inf' oddIdx_nonempty fun i => altPref v i.val

private lemma highBound_zero : highBound (0 : Fin 30 → ℤ) = 0 := by
  have hle : highBound (0 : Fin 30 → ℤ) ≤ 0 := by
    have := Finset.inf'_le (fun i : Fin 30 => altPref (0 : Fin 30 → ℤ) i.val) (show (1 : Fin 30) ∈ OddIdx by decide)
    simpa [highBound, altPref_zero] using this
  have hge : 0 ≤ highBound (0 : Fin 30 → ℤ) := by
    rw [highBound, Finset.le_inf'_iff]
    intro i _; simp [altPref_zero]
  omega

private def lamOf (v : Fin 30 → ℤ) (t : ℤ) (i : Fin 30) : ℤ :=
  altPref v i.val + (-1 : ℤ) ^ i.val * t

private lemma lamOf_zero (v : Fin 30 → ℤ) (t : ℤ) : lamOf v t 0 = t := by
  simp [lamOf, altPref]

private lemma fin30_pred_val {r : ℕ} (hr : r < 30) (hr0 : r ≠ 0) :
    (⟨r, hr⟩ : Fin 30) - 1 = ⟨r - 1, by omega⟩ := by
  ext
  have h : (⟨r, hr⟩ - (1 : Fin 30)).val = (30 - 1 + r) % 30 := by simp [Fin.sub_def]
  rw [h]; dsimp; omega

private lemma lamOf_pair_sum (v : Fin 30 → ℤ) (t : ℤ)
    (hbal : ∑ k ∈ EvenIdx, v k = ∑ k ∈ OddIdx, v k) (r : Fin 30) :
    lamOf v t (r - 1) + lamOf v t r = v r := by
  rcases r with ⟨r, hr⟩
  by_cases hr0 : r = 0
  · subst hr0
    change lamOf v t ⟨29, by decide⟩ + lamOf v t ⟨0, by decide⟩ = v ⟨0, by decide⟩
    simp only [lamOf, altPref_29, hbal, sub_self, zero_add]
    have hp29 : (-1 : ℤ) ^ 29 = -1 := by decide
    rw [hp29]; simp [altPref]
  · rw [fin30_pred_val hr hr0]
    simp only [lamOf]
    have hr1 : (r - 1) + 1 = r := by omega
    have hpow : (-1 : ℤ) ^ (r - 1) + (-1 : ℤ) ^ r = 0 := by
      conv_lhs => rhs; rw [← hr1, pow_succ]
      ring
    have hap : altPref v (r - 1) + altPref v r = v ⟨r, hr⟩ := by
      have h := altPref_add_succ v (r - 1)
      have hidx : (⟨((r - 1) + 1) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = ⟨r, hr⟩ := by
        ext; dsimp; omega
      rw [hidx] at h
      rwa [hr1] at h
    calc altPref v (r - 1) + (-1) ^ (r - 1) * t + (altPref v r + (-1) ^ r * t)
        = (altPref v (r - 1) + altPref v r) + ((-1) ^ (r - 1) + (-1) ^ r) * t := by ring
      _ = v ⟨r, hr⟩ := by rw [hap, hpow, zero_mul, add_zero]

private lemma lamOf_sum (v : Fin 30 → ℤ) (t : ℤ)
    (hbal : ∑ k ∈ EvenIdx, v k = ∑ k ∈ OddIdx, v k) :
    ∑ i : Fin 30, lamOf v t i = ∑ k ∈ OddIdx, v k := by
  have h1 : (∑ i : Fin 30, lamOf v t i) + (∑ i : Fin 30, lamOf v t i) =
      ∑ r : Fin 30, v r := by
    have hshift : ∑ i : Fin 30, lamOf v t (i - 1) = ∑ i : Fin 30, lamOf v t i :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin 30)) _ _ (fun _ => rfl)
    calc (∑ i : Fin 30, lamOf v t i) + (∑ i : Fin 30, lamOf v t i)
        = (∑ i : Fin 30, lamOf v t (i - 1)) + (∑ i : Fin 30, lamOf v t i) := by rw [hshift]
      _ = ∑ r : Fin 30, (lamOf v t (r - 1) + lamOf v t r) := by rw [← Finset.sum_add_distrib]
      _ = ∑ r : Fin 30, v r := Finset.sum_congr rfl fun r _ => lamOf_pair_sum v t hbal r
  have h2 : ∑ r : Fin 30, v r = (∑ k ∈ EvenIdx, v k) + (∑ k ∈ OddIdx, v k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp [EvenIdx, OddIdx]; omega
    · rw [Finset.disjoint_left]; intro k h1 h2; simp [EvenIdx, OddIdx] at h1 h2; omega
  linarith

private lemma lamOf_nonneg_iff (v : Fin 30 → ℤ) (t : ℤ) :
    (∀ i : Fin 30, 0 ≤ lamOf v t i) ↔ lowBound v ≤ t ∧ t ≤ highBound v := by
  constructor
  · intro h
    constructor
    · rw [lowBound, Finset.sup'_le_iff]
      intro i hi
      have h0 := h i
      simp only [EvenIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hpow : (-1 : ℤ) ^ i.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr hi)
      simp only [lamOf, hpow, one_mul] at h0
      linarith
    · rw [highBound, Finset.le_inf'_iff]
      intro i hi
      have h0 := h i
      simp only [OddIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hpow : (-1 : ℤ) ^ i.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hi)
      simp only [lamOf, hpow] at h0
      linarith
  · rintro ⟨hlo, hhi⟩ i
    rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
    · have hi : i ∈ EvenIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
      have hle : -altPref v i.val ≤ t := (Finset.le_sup' (fun j : Fin 30 => -altPref v j.val) hi).trans hlo
      have hpow : (-1 : ℤ) ^ i.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
      simp only [lamOf, hpow, one_mul]; linarith
    · have hi : i ∈ OddIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩
      have hle : t ≤ altPref v i.val := hhi.trans (Finset.inf'_le (fun j : Fin 30 => altPref v j.val) hi)
      have hpow : (-1 : ℤ) ^ i.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ho)
      simp only [lamOf, hpow]; linarith

private lemma real_lam_unique (v : Fin 30 → ℤ) (μ : Fin 30 → ℝ)
    (hsum : ∀ r : Fin 30, μ (r - 1) + μ r = (v r : ℝ)) (i : Fin 30) :
    μ i = (altPref v i.val : ℝ) + (-1 : ℝ) ^ i.val * μ 0 := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => simp [altPref]
  | succ m ih =>
    have ihm := ih (by omega)
    have hstep := hsum ⟨m + 1, hn⟩
    rw [fin30_pred_val hn (by omega)] at hstep
    simp only [Nat.add_sub_cancel] at hstep
    have hap : altPref v (m + 1) = v ⟨m + 1, hn⟩ - altPref v m := by
      have hidx : (⟨(m + 1) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = ⟨m + 1, hn⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt hn
      simp only [altPref, hidx]
    rw [hap]
    push_cast
    rw [pow_succ]
    dsimp only at ihm
    linarith [ihm, hstep]

private lemma fin30_eq_add_one_iff (r i : Fin 30) : (r = i + 1) ↔ (i = r - 1) := by
  constructor
  · intro h; exact (eq_sub_iff_add_eq.mpr h.symm)
  · intro h; exact (sub_eq_iff_eq_add.mp h.symm)

private lemma inDilateSingle_mp (k : ℕ) (z : SingleLattice) (hz : InDilateSingle k z) :
    (∑ r ∈ EvenIdx, z.1 r = (k : ℤ)) ∧
    (∑ r ∈ OddIdx, z.1 r = (k : ℤ)) ∧
    lowBound z.1 ≤ highBound z.1 ∧
    332 * lowBound z.1 ≤ z.2 ∧
    z.2 ≤ 332 * highBound z.1 + (k : ℤ) := by
  rcases hz with ⟨x, hxQ, hkx⟩
  obtain ⟨w, hw0, hw1, rfl⟩ := (mem_Q_iff x).mp hxQ
  let μ : Fin 30 → ℝ := fun i => (k : ℝ) * (w (i, 0) + w (i, 1))
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => mul_nonneg (Nat.cast_nonneg k) (add_nonneg (hw0 _) (hw0 _))
  have hz_eq : ∀ r : Fin 30, (z.1 r : ℝ) = μ (r - 1) + μ r := by
    intro r
    have hr := congrArg (fun v : SingleSpace => v.1 r) hkx
    simp only [embedSingle, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum] at hr
    rw [← hr, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin 30,
        ∑ j : Fin 2, (k : ℝ) * (w (i, j) * (generator i j).1 r) =
        μ i * ((if r = i then (1 : ℝ) else 0) + (if r = i + 1 then 1 else 0)) := by
      intro i; rw [Fin.sum_univ_two]; simp only [μ, generator_coord]; ring
    simp_rw [hterm]
    have hsplit : ∑ i : Fin 30, μ i * ((if r = i then (1 : ℝ) else 0) + (if r = i + 1 then 1 else 0)) =
        (∑ i : Fin 30, if i = r then μ i else 0) + (∑ i : Fin 30, if i = r - 1 then μ i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eq_comm (a := r) (b := i), fin30_eq_add_one_iff r i]
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [add_comm]
  have h_even_r : (∑ r ∈ EvenIdx, (z.1 r : ℝ)) = (k : ℝ) := by
    have hr := congrArg Prod.fst hkx
    calc ∑ r ∈ EvenIdx, (z.1 r : ℝ)
        = ∑ r ∈ EvenIdx, ((k : ℝ) • ∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have := congrFun hr r; simpa [embedSingle] using this.symm
      _ = (k : ℝ) * ∑ p : Fin 30 × Fin 2, w p * ∑ r ∈ EvenIdx, (generator p.1 p.2).1 r := by
            simp only [Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      _ = (k : ℝ) := by simp [generator_sum_even, hw1]
  have h_odd_r : (∑ r ∈ OddIdx, (z.1 r : ℝ)) = (k : ℝ) := by
    have hr := congrArg Prod.fst hkx
    calc ∑ r ∈ OddIdx, (z.1 r : ℝ)
        = ∑ r ∈ OddIdx, ((k : ℝ) • ∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2).1 r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have := congrFun hr r; simpa [embedSingle] using this.symm
      _ = (k : ℝ) * ∑ p : Fin 30 × Fin 2, w p * ∑ r ∈ OddIdx, (generator p.1 p.2).1 r := by
            simp only [Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      _ = (k : ℝ) := by simp [generator_sum_odd, hw1]
  have h_even : ∑ r ∈ EvenIdx, z.1 r = (k : ℤ) := by exact_mod_cast h_even_r
  have h_odd : ∑ r ∈ OddIdx, z.1 r = (k : ℤ) := by exact_mod_cast h_odd_r
  have hμ_form := real_lam_unique z.1 μ (fun r => (hz_eq r).symm)
  have hlo_le : (lowBound z.1 : ℝ) ≤ μ 0 := by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' evenIdx_nonempty (fun i : Fin 30 => -altPref z.1 i.val)
    change lowBound z.1 = -altPref z.1 i₀.val at heq
    rw [heq]
    have h0 := hμ0 i₀
    rw [hμ_form i₀] at h0
    have he : i₀.val % 2 = 0 := (Finset.mem_filter.mp hi₀).2
    have hpow : (-1 : ℝ) ^ i₀.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
    rw [hpow, one_mul] at h0
    push_cast; linarith
  have hhi_ge : μ 0 ≤ (highBound z.1 : ℝ) := by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' oddIdx_nonempty (fun i : Fin 30 => altPref z.1 i.val)
    change highBound z.1 = altPref z.1 i₀.val at heq
    rw [heq]
    have h0 := hμ0 i₀
    rw [hμ_form i₀] at h0
    have ho : i₀.val % 2 = 1 := (Finset.mem_filter.mp hi₀).2
    have hpow : (-1 : ℝ) ^ i₀.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ho)
    rw [hpow] at h0
    linarith
  have h_snd : (z.2 : ℝ) = 332 * μ 0 + (k : ℝ) * ∑ i : Fin 30, w (i, 1) := by
    have hs := congrArg Prod.snd hkx
    simp only [embedSingle, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, Finset.mul_sum] at hs
    rw [← hs, Fintype.sum_prod_type]
    have hsplit : ∑ i : Fin 30, ∑ j : Fin 2, (k : ℝ) * (w (i, j) * (generator i j).2) =
        (∑ i : Fin 30, if i = 0 then (332 : ℝ) * μ i else 0) +
          (k : ℝ) * ∑ i : Fin 30, w (i, 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      simp only [generator_height, μ, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq']
    simp
  have hsum_w1_lo : 0 ≤ ∑ i : Fin 30, w (i, 1) := Finset.sum_nonneg fun i _ => hw0 (i, 1)
  have hsum_w1_hi : ∑ i : Fin 30, w (i, 1) ≤ 1 := by
    calc ∑ i : Fin 30, w (i, 1) ≤ ∑ i : Fin 30, (w (i, 0) + w (i, 1)) :=
          Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hw0 (i, 0))
      _ = ∑ p : Fin 30 × Fin 2, w p := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => (Fin.sum_univ_two (fun j => w (i, j))).symm
      _ = 1 := hw1
  have hlo_le_hi : lowBound z.1 ≤ highBound z.1 := by
    have : (lowBound z.1 : ℝ) ≤ (highBound z.1 : ℝ) := hlo_le.trans hhi_ge
    exact_mod_cast this
  have hz2_lo : 332 * lowBound z.1 ≤ z.2 := by
    have : ((332 * lowBound z.1 : ℤ) : ℝ) ≤ (z.2 : ℝ) := by
      rw [h_snd]; push_cast
      have : 0 ≤ (k : ℝ) * ∑ i : Fin 30, w (i, 1) := mul_nonneg (Nat.cast_nonneg k) hsum_w1_lo
      linarith
    exact_mod_cast this
  have hz2_hi : z.2 ≤ 332 * highBound z.1 + (k : ℤ) := by
    have : (z.2 : ℝ) ≤ ((332 * highBound z.1 + (k : ℤ) : ℤ) : ℝ) := by
      rw [h_snd]; push_cast
      have : (k : ℝ) * ∑ i : Fin 30, w (i, 1) ≤ (k : ℝ) := by
        calc (k : ℝ) * ∑ i : Fin 30, w (i, 1) ≤ (k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hsum_w1_hi (Nat.cast_nonneg k)
          _ = (k : ℝ) := mul_one _
      linarith
    exact_mod_cast this
  exact ⟨h_even, h_odd, hlo_le_hi, hz2_lo, hz2_hi⟩

private lemma inDilateSingle_mpr (k : ℕ) (z : SingleLattice)
    (h_even : ∑ r ∈ EvenIdx, z.1 r = (k : ℤ))
    (h_odd : ∑ r ∈ OddIdx, z.1 r = (k : ℤ))
    (hlo_hi : lowBound z.1 ≤ highBound z.1)
    (hz2_lo : 332 * lowBound z.1 ≤ z.2)
    (hz2_hi : z.2 ≤ 332 * highBound z.1 + (k : ℤ)) :
    InDilateSingle k z := by
  by_cases hk0 : k = 0
  · subst hk0
    have hbal : ∑ r ∈ EvenIdx, z.1 r = ∑ r ∈ OddIdx, z.1 r := h_even.trans h_odd.symm
    have hnn := (lamOf_nonneg_iff z.1 (lowBound z.1)).mpr ⟨le_rfl, hlo_hi⟩
    have hsum0 : ∑ i : Fin 30, lamOf z.1 (lowBound z.1) i = 0 := by
      rw [lamOf_sum z.1 _ hbal, h_odd]; rfl
    have hlam0 : ∀ i : Fin 30, lamOf z.1 (lowBound z.1) i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum0 i (Finset.mem_univ i)
    have hz1 : z.1 = 0 := by
      ext r
      have := lamOf_pair_sum z.1 (lowBound z.1) hbal r
      rw [hlam0 (r - 1), hlam0 r, add_zero] at this
      exact this.symm
    have hlow0 : lowBound z.1 = 0 := by
      have := hlam0 0; rw [lamOf_zero] at this; exact this
    have hhi0 : highBound z.1 = 0 := by rw [hz1]; exact highBound_zero
    have hz2 : z.2 = 0 := by omega
    refine ⟨generator 0 0, generator_mem_Q 0 0, ?_⟩
    ext
    · simp [embedSingle, hz1]
    · simp [embedSingle, hz2]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hbal : ∑ r ∈ EvenIdx, z.1 r = ∑ r ∈ OddIdx, z.1 r := h_even.trans h_odd.symm
    have hts : ∃ t s : ℝ, (lowBound z.1 : ℝ) ≤ t ∧ t ≤ (highBound z.1 : ℝ) ∧
        0 ≤ s ∧ s ≤ (k : ℝ) ∧ 332 * t + s = (z.2 : ℝ) := by
      by_cases hbig : (z.2 : ℝ) ≤ 332 * (lowBound z.1 : ℝ) + (k : ℝ)
      · refine ⟨(lowBound z.1 : ℝ), (z.2 : ℝ) - 332 * (lowBound z.1 : ℝ), le_rfl,
          by exact_mod_cast hlo_hi, ?_, ?_, by ring⟩
        · have : ((332 * lowBound z.1 : ℤ) : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hz2_lo
          push_cast at this; linarith
        · linarith
      · refine ⟨((z.2 : ℝ) - (k : ℝ)) / 332, (k : ℝ), ?_, ?_, le_of_lt hkpos, le_rfl, by ring⟩
        · linarith
        · have : (z.2 : ℝ) ≤ ((332 * highBound z.1 + (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz2_hi
          push_cast at this; linarith
    obtain ⟨t, s, htlo, hthi, hs0, hsk, hts_eq⟩ := hts
    let μ : Fin 30 → ℝ := fun i => (altPref z.1 i.val : ℝ) + (-1 : ℝ) ^ i.val * t
    have hμ0 : ∀ i : Fin 30, 0 ≤ μ i := by
      intro i
      rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
      · have hi : i ∈ EvenIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
        have hle : ((-altPref z.1 i.val : ℤ) : ℝ) ≤ (lowBound z.1 : ℝ) := by
          exact_mod_cast Finset.le_sup' (fun j : Fin 30 => -altPref z.1 j.val) hi
        have hpow : (-1 : ℝ) ^ i.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
        simp only [μ, hpow, one_mul]; push_cast at hle; linarith
      · have hi : i ∈ OddIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩
        have hle : (highBound z.1 : ℝ) ≤ (altPref z.1 i.val : ℝ) := by
          exact_mod_cast Finset.inf'_le (fun j : Fin 30 => altPref z.1 j.val) hi
        have hpow : (-1 : ℝ) ^ i.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ho)
        simp only [μ, hpow]; linarith
    have hμ_pair : ∀ r : Fin 30, μ (r - 1) + μ r = (z.1 r : ℝ) := by
      intro r
      rcases r with ⟨r, hr⟩
      by_cases hr0 : r = 0
      · subst hr0
        change μ ⟨29, by decide⟩ + μ ⟨0, by decide⟩ = (z.1 ⟨0, by decide⟩ : ℝ)
        dsimp only [μ]
        rw [altPref_29, hbal, sub_self, zero_add]
        simp only [altPref]
        have hp29 : (-1 : ℝ) ^ 29 = -1 := by norm_num
        rw [hp29]; push_cast; ring
      · rw [fin30_pred_val hr hr0]
        simp only [μ]
        have hr1 : (r - 1) + 1 = r := by omega
        have hpow : (-1 : ℝ) ^ (r - 1) + (-1 : ℝ) ^ r = 0 := by
          conv_lhs => rhs; rw [← hr1, pow_succ]
          ring
        have hap : (altPref z.1 (r - 1) : ℝ) + (altPref z.1 r : ℝ) = (z.1 ⟨r, hr⟩ : ℝ) := by
          have h := altPref_add_succ z.1 (r - 1)
          have hidx : (⟨((r - 1) + 1) % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = ⟨r, hr⟩ := by
            ext; dsimp; omega
          rw [hidx] at h
          rw [hr1] at h
          exact_mod_cast h
        calc (altPref z.1 (r - 1) : ℝ) + (-1) ^ (r - 1) * t + ((altPref z.1 r : ℝ) + (-1) ^ r * t)
            = ((altPref z.1 (r - 1) : ℝ) + (altPref z.1 r : ℝ)) +
                ((-1) ^ (r - 1) + (-1) ^ r) * t := by ring
          _ = (z.1 ⟨r, hr⟩ : ℝ) := by rw [hap, hpow, zero_mul, add_zero]
    have hμ_sum : ∑ i : Fin 30, μ i = (k : ℝ) := by
      have h1 : (∑ i : Fin 30, μ i) + (∑ i : Fin 30, μ i) = ∑ r : Fin 30, (z.1 r : ℝ) := by
        have hshift : ∑ i : Fin 30, μ (i - 1) = ∑ i : Fin 30, μ i :=
          Fintype.sum_equiv (Equiv.subRight (1 : Fin 30)) _ _ (fun _ => rfl)
        calc (∑ i : Fin 30, μ i) + (∑ i : Fin 30, μ i)
            = (∑ i : Fin 30, μ (i - 1)) + (∑ i : Fin 30, μ i) := by rw [hshift]
          _ = ∑ r : Fin 30, (μ (r - 1) + μ r) := by rw [← Finset.sum_add_distrib]
          _ = ∑ r : Fin 30, (z.1 r : ℝ) := Finset.sum_congr rfl fun r _ => hμ_pair r
      have h2 : ∑ r : Fin 30, (z.1 r : ℝ) =
          (∑ r ∈ EvenIdx, (z.1 r : ℝ)) + (∑ r ∈ OddIdx, (z.1 r : ℝ)) := by
        rw [← Finset.sum_union evenIdx_disjoint_oddIdx, evenIdx_union_oddIdx]
      have heR : ∑ r ∈ EvenIdx, (z.1 r : ℝ) = (k : ℝ) := by exact_mod_cast h_even
      have hoR : ∑ r ∈ OddIdx, (z.1 r : ℝ) = (k : ℝ) := by exact_mod_cast h_odd
      linarith
    let α : ℝ := s / (k : ℝ)
    have hα0 : 0 ≤ α := div_nonneg hs0 (le_of_lt hkpos)
    have hα1 : α ≤ 1 := (div_le_one hkpos).mpr hsk
    let w : Fin 30 × Fin 2 → ℝ := fun p =>
      if p.2 = 0 then (1 - α) * (μ p.1 / (k : ℝ)) else α * (μ p.1 / (k : ℝ))
    have hw0 : ∀ p, 0 ≤ w p := by
      rintro ⟨i, j⟩; dsimp only [w]; split_ifs
      · exact mul_nonneg (by linarith) (div_nonneg (hμ0 i) (le_of_lt hkpos))
      · exact mul_nonneg hα0 (div_nonneg (hμ0 i) (le_of_lt hkpos))
    have hw1 : ∑ p : Fin 30 × Fin 2, w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ i : Fin 30, ∑ j : Fin 2, w (i, j) = μ i / (k : ℝ) := by
        intro i; rw [Fin.sum_univ_two]; simp [w]; ring
      simp_rw [hpair, ← Finset.sum_div, hμ_sum, div_self hkpos.ne']
    refine ⟨∑ p : Fin 30 × Fin 2, w p • generator p.1 p.2,
      (mem_Q_iff _).mpr ⟨w, hw0, hw1, rfl⟩, ?_⟩
    apply Prod.ext
    · ext r
      simp only [embedSingle, Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i : Fin 30,
          ∑ j : Fin 2, (k : ℝ) * (w (i, j) * (generator i j).1 r) =
          μ i * ((if r = i then (1 : ℝ) else 0) + (if r = i + 1 then 1 else 0)) := by
        intro i; rw [Fin.sum_univ_two]; simp only [w, generator_coord]
        have hne01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, hne01]
        field_simp [hkpos.ne']; ring
      simp_rw [hterm]
      have hsplit : ∑ i : Fin 30, μ i * ((if r = i then (1 : ℝ) else 0) + (if r = i + 1 then 1 else 0)) =
          (∑ i : Fin 30, if i = r then μ i else 0) + (∑ i : Fin 30, if i = r - 1 then μ i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eq_comm (a := r) (b := i), fin30_eq_add_one_iff r i]
        split_ifs <;> ring
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [add_comm, hμ_pair r]
    · simp only [embedSingle, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i : Fin 30,
          ∑ j : Fin 2, (k : ℝ) * (w (i, j) * (generator i j).2) =
          (if i = 0 then (332 : ℝ) * μ i else 0) + α * μ i := by
        intro i; rw [Fin.sum_univ_two]; simp only [w, generator_height, Fin.val_zero, Fin.val_one,
          Nat.cast_zero, Nat.cast_one]
        have hne01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [↓reduceIte, hne01]
        split_ifs <;> (field_simp [hkpos.ne']; ring)
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hμ_sum]
      have hμ0_eq : μ 0 = t := by simp [μ, altPref]
      simp only [Finset.mem_univ, ↓reduceIte, hμ0_eq, α]
      field_simp [hkpos.ne']
      linarith

private lemma inDilateSingle_iff (k : ℕ) (z : SingleLattice) :
    InDilateSingle k z ↔
      (∑ r ∈ EvenIdx, z.1 r = (k : ℤ)) ∧
      (∑ r ∈ OddIdx, z.1 r = (k : ℤ)) ∧
      lowBound z.1 ≤ highBound z.1 ∧
      332 * lowBound z.1 ≤ z.2 ∧
      z.2 ≤ 332 * highBound z.1 + (k : ℤ) :=
  ⟨inDilateSingle_mp k z, fun ⟨h1, h2, h3, h4, h5⟩ => inDilateSingle_mpr k z h1 h2 h3 h4 h5⟩

/-! ### Part 3: Very ampleness (`HasDecomposition k` for all `k ≥ 332`) -/

private def genLattice (i : Fin 30) (j : Fin 2) : SingleLattice :=
  (fun k => (if k = i then (1 : ℤ) else 0) + (if k = i + 1 then 1 else 0),
    (if i = 0 then (332 : ℤ) else 0) + (j.val : ℤ))

private lemma embed_genLattice (i : Fin 30) (j : Fin 2) :
    embedSingle (genLattice i j) = generator i j := by
  apply Prod.ext
  · ext r; simp [embedSingle, genLattice, generator]
  · simp [embedSingle, genLattice, generator]

private lemma card_filter_list_get {α : Type*} [DecidableEq α] (L : List α) (a : α) :
    ((Finset.univ : Finset (Fin L.length)).filter fun t => L.get t = a).card = L.count a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    change (∑ t : Fin (xs.length + 1), if (x :: xs).get t = a then 1 else 0) = (x :: xs).count a
    rw [Fin.sum_univ_succ, List.count_cons]
    simp only [List.get_eq_getElem] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih, beq_iff_eq]
    by_cases h : x = a
    · simp [h, add_comm]
    · simp [h]

private lemma list_count_flatMap_replicate {α : Type*} [DecidableEq α]
    (L : List α) (c : α → ℕ) (i : α) :
    (L.flatMap fun x => List.replicate (c x) x).count i =
      (L.map fun x => if x = i then c x else 0).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.map_cons,
      List.sum_cons, ih]
    by_cases h : x = i
    · simp [h]
    · simp [h, Ne.symm h]

private lemma exists_edge_assignment (k : ℕ) (c : Fin 30 → ℕ) (hsum : ∑ i : Fin 30, c i = k) :
    ∃ idxOf : Fin k → Fin 30,
      ∀ i : Fin 30, ((Finset.univ : Finset (Fin k)).filter fun t => idxOf t = i).card = c i := by
  let edgeList : List (Fin 30) := (List.finRange 30).flatMap fun i => List.replicate (c i) i
  have hlen : edgeList.length = k := by
    simp only [edgeList, List.length_flatMap, List.length_replicate, ← hsum, Fin.sum_univ_def]
  refine ⟨fun t => edgeList.get (Fin.cast hlen.symm t), fun i => ?_⟩
  have h1 : ((Finset.univ : Finset (Fin k)).filter fun t => edgeList.get (Fin.cast hlen.symm t) = i).card =
      ((Finset.univ : Finset (Fin edgeList.length)).filter fun t => edgeList.get t = i).card := by
    refine Finset.card_bij (fun t _ => Fin.cast hlen.symm t) ?_ ?_ ?_
    · intro t ht; simpa using ht
    · intro t1 _ t2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro t ht
      refine ⟨Fin.cast hlen t, ?_, by ext; rfl⟩
      simpa using ht
  rw [h1, card_filter_list_get, list_count_flatMap_replicate]
  have hsum_list : ((List.finRange 30).map fun x => if x = i then c x else 0).sum =
      ∑ x : Fin 30, if x = i then c x else 0 := (Fin.sum_univ_def _).symm
  rw [hsum_list, Finset.sum_ite_eq']
  simp

private lemma hasDecompositionSingle (k : ℕ) (hk : 332 ≤ k) (z : SingleLattice)
    (hz : InDilateSingle k z) :
    ∃ v : Fin k → SingleLattice,
      (∀ t : Fin k, embedSingle (v t) ∈ Q) ∧ (∑ t : Fin k, v t) = z := by
  obtain ⟨h_even, h_odd, hlo_hi, hz2_lo, hz2_hi⟩ := (inDilateSingle_iff k z).mp hz
  have hbal : ∑ r ∈ EvenIdx, z.1 r = ∑ r ∈ OddIdx, z.1 r := h_even.trans h_odd.symm
  let m : ℤ := min (highBound z.1) (max (lowBound z.1) (z.2 / 332))
  have hm_lo : lowBound z.1 ≤ m := le_min hlo_hi (le_max_left _ _)
  have hm_hi : m ≤ highBound z.1 := min_le_left _ _
  have hm_z2_lo : 332 * m ≤ z.2 := by
    have h1 : 332 * (z.2 / 332) ≤ z.2 := by omega
    have h2 : 332 * max (lowBound z.1) (z.2 / 332) ≤ z.2 := by
      rcases le_total (lowBound z.1) (z.2 / 332) with h | h
      · rw [max_eq_right h]; exact h1
      · rw [max_eq_left h]; exact hz2_lo
    calc 332 * m ≤ 332 * max (lowBound z.1) (z.2 / 332) := by
          gcongr; exact min_le_right _ _
      _ ≤ z.2 := h2
  have hm_z2_hi : z.2 ≤ 332 * m + (k : ℤ) := by
    rcases le_total (highBound z.1) (max (lowBound z.1) (z.2 / 332)) with h | h
    · have : m = highBound z.1 := min_eq_left h
      rw [this]; exact hz2_hi
    · have : m = max (lowBound z.1) (z.2 / 332) := min_eq_right h
      have hm_ge : z.2 / 332 ≤ m := this ▸ le_max_right _ _
      omega
  have hlam_nn := (lamOf_nonneg_iff z.1 m).mpr ⟨hm_lo, hm_hi⟩
  let c : Fin 30 → ℕ := fun i => (lamOf z.1 m i).toNat
  have hc_cast : ∀ i : Fin 30, (c i : ℤ) = lamOf z.1 m i := fun i =>
    Int.toNat_of_nonneg (hlam_nn i)
  have hc_sum : ∑ i : Fin 30, c i = k := by
    have h1 : ((∑ i : Fin 30, c i : ℕ) : ℤ) = (k : ℤ) := by
      push_cast; simp_rw [hc_cast]; rw [lamOf_sum z.1 m hbal, h_odd]
    exact_mod_cast h1
  let s : ℕ := (z.2 - 332 * m).toNat
  have hs_cast : (s : ℤ) = z.2 - 332 * m := Int.toNat_of_nonneg (by omega)
  have hs_le : s ≤ k := by omega
  obtain ⟨idxOf, hcount⟩ := exists_edge_assignment k c hc_sum
  let v : Fin k → SingleLattice := fun t =>
    genLattice (idxOf t) (if t.val < s then 1 else 0)
  refine ⟨v, fun t => ?_, ?_⟩
  · rw [embed_genLattice]; exact generator_mem_Q _ _
  · apply Prod.ext
    · ext r
      simp only [Prod.fst_sum, Finset.sum_apply, v, genLattice]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ t : Fin k, (if r = idxOf t then (1 : ℤ) else 0) = (c r : ℤ) := by
        have : (∑ t : Fin k, if r = idxOf t then (1 : ℤ) else 0) =
            (((Finset.univ : Finset (Fin k)).filter fun t => idxOf t = r).card : ℤ) := by
          rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun t _ => by simp [eq_comm]
        rw [this, hcount r]
      have h2 : ∑ t : Fin k, (if r = idxOf t + 1 then (1 : ℤ) else 0) = (c (r - 1) : ℤ) := by
        have : (∑ t : Fin k, if r = idxOf t + 1 then (1 : ℤ) else 0) =
            (((Finset.univ : Finset (Fin k)).filter fun t => idxOf t = r - 1).card : ℤ) := by
          rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun t _ => by simp [fin30_eq_add_one_iff r (idxOf t)]
        rw [this, hcount (r - 1)]
      rw [h1, h2, hc_cast r, hc_cast (r - 1), add_comm, lamOf_pair_sum z.1 m hbal r]
    · simp only [Prod.snd_sum, v, genLattice]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ t : Fin k, (if idxOf t = 0 then (332 : ℤ) else 0) = 332 * (c 0 : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, hcount 0, nsmul_eq_mul, mul_comm]
      have h2 : ∑ t : Fin k, (((if t.val < s then (1 : Fin 2) else 0).val : ℕ) : ℤ) = (s : ℤ) := by
        have : (∑ t : Fin k, (((if t.val < s then (1 : Fin 2) else 0).val : ℕ) : ℤ)) =
            (((Finset.univ : Finset (Fin k)).filter fun t => t.val < s).card : ℤ) := by
          rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        rw [this]
        have hcard_lt : ((Finset.univ : Finset (Fin k)).filter fun t => t.val < s).card = s := by
          calc ((Finset.univ : Finset (Fin k)).filter fun t => t.val < s).card
              = (Finset.range s).card := by
                refine Finset.card_bij (fun (t : Fin k) _ => t.val) ?_ ?_ ?_
                · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
                · intro t1 _ t2 _ h; exact Fin.ext h
                · intro a ha
                  have ha' : a < s := Finset.mem_range.mp ha
                  exact ⟨⟨a, lt_of_lt_of_le ha' hs_le⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
            _ = s := Finset.card_range s
        rw [hcard_lt]
      rw [h1, h2, hc_cast 0, lamOf_zero, hs_cast]
      ring

private lemma part3_very_ample : ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, N ≤ k → HasDecomposition k := by
  refine ⟨332, by decide, fun k hk z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := (inDilate_iff k z).mp hz
  obtain ⟨v1, hv1Q, hv1s⟩ := hasDecompositionSingle k hk z.1 hz1
  obtain ⟨v2, hv2Q, hv2s⟩ := hasDecompositionSingle k hk z.2 hz2
  refine ⟨fun t => (v1 t, v2 t), fun t => ⟨hv1Q t, hv2Q t⟩, ?_⟩
  exact Prod.ext (by simp [Prod.fst_sum, hv1s]) (by simp [Prod.snd_sum, hv2s])

/-! ### Part 4: Non-IDP (`¬ HasDecomposition 15`) -/

private lemma Q_lattice_height (z : SingleLattice) (hz : embedSingle z ∈ Q) :
    0 ≤ z.2 ∧ (z.2 ≤ 1 ∨ 332 ≤ z.2) := by
  have h1 : InDilateSingle 1 z := ⟨embedSingle z, hz, by simp⟩
  obtain ⟨h_even, h_odd, hlo_hi, hz2_lo, hz2_hi⟩ := (inDilateSingle_iff 1 z).mp h1
  have hbal : ∑ r ∈ EvenIdx, z.1 r = ∑ r ∈ OddIdx, z.1 r := h_even.trans h_odd.symm
  have hlo0 : 0 ≤ lowBound z.1 := by
    have hle : -altPref z.1 0 ≤ lowBound z.1 :=
      Finset.le_sup' (fun i : Fin 30 => -altPref z.1 i.val) (show (0 : Fin 30) ∈ EvenIdx by decide)
    simpa [altPref] using hle
  have hlam_lo := (lamOf_nonneg_iff z.1 (lowBound z.1)).mpr ⟨le_rfl, hlo_hi⟩
  have hlam_hi := (lamOf_nonneg_iff z.1 (highBound z.1)).mpr ⟨hlo_hi, le_rfl⟩
  have hsum_hi : ∑ i : Fin 30, lamOf z.1 (highBound z.1) i = 1 := by
    rw [lamOf_sum z.1 _ hbal, h_odd]; rfl
  have heq : lowBound z.1 = highBound z.1 := by
    by_contra hne
    have hlt : lowBound z.1 < highBound z.1 := lt_of_le_of_ne hlo_hi hne
    have heven_ge1 : ∀ i ∈ EvenIdx, 1 ≤ lamOf z.1 (highBound z.1) i := by
      intro i hi
      have h0 := hlam_lo i
      have he : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hpow : (-1 : ℤ) ^ i.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
      simp only [lamOf, hpow, one_mul] at h0 ⊢
      omega
    have h15 : (15 : ℤ) ≤ ∑ i : Fin 30, lamOf z.1 (highBound z.1) i := by
      calc (15 : ℤ) = ∑ _i ∈ EvenIdx, (1 : ℤ) := by simp [evenIdx_card]
        _ ≤ ∑ i ∈ EvenIdx, lamOf z.1 (highBound z.1) i := Finset.sum_le_sum heven_ge1
        _ ≤ ∑ i : Fin 30, lamOf z.1 (highBound z.1) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hlam_hi i)
    omega
  rw [← heq] at hz2_hi
  have hlow_le1 : lowBound z.1 ≤ 1 := by
    have hsum_lo : ∑ i : Fin 30, lamOf z.1 (lowBound z.1) i = 1 := by
      rw [lamOf_sum z.1 _ hbal, h_odd]; rfl
    have hle : lamOf z.1 (lowBound z.1) 0 ≤ ∑ i : Fin 30, lamOf z.1 (lowBound z.1) i :=
      Finset.single_le_sum (fun i _ => hlam_lo i) (Finset.mem_univ 0)
    rw [lamOf_zero, hsum_lo] at hle
    exact hle
  omega

private lemma altPref_ones (m : ℕ) : altPref (fun _ => (1 : ℤ)) m = (m % 2 : ℤ) := by
  induction m with
  | zero => simp [altPref]
  | succ m ih =>
    simp only [altPref, ih]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

private lemma part4_not_idp : ∃ k : ℕ, 2 ≤ k ∧ ¬ HasDecomposition k := by
  refine ⟨15, by decide, fun hdec => ?_⟩
  let z0 : SingleLattice := (fun _ => 1, 166)
  have hlo0 : lowBound z0.1 = 0 := by
    have hle : lowBound z0.1 ≤ 0 := by
      rw [lowBound, Finset.sup'_le_iff]
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      dsimp only [z0]; rw [altPref_ones]; omega
    have hge : 0 ≤ lowBound z0.1 := by
      have h : -altPref z0.1 0 ≤ lowBound z0.1 :=
        Finset.le_sup' (fun i : Fin 30 => -altPref z0.1 i.val) (show (0 : Fin 30) ∈ EvenIdx by decide)
      simpa [altPref] using h
    omega
  have hhi0 : highBound z0.1 = 1 := by
    have hge : 1 ≤ highBound z0.1 := by
      rw [highBound, Finset.le_inf'_iff]
      intro i hi
      have ho := (Finset.mem_filter.mp hi).2
      dsimp only [z0]; rw [altPref_ones]; omega
    have hle : highBound z0.1 ≤ 1 := by
      have h : highBound z0.1 ≤ altPref z0.1 1 :=
        Finset.inf'_le (fun i : Fin 30 => altPref z0.1 i.val) (show (1 : Fin 30) ∈ OddIdx by decide)
      simpa [z0, altPref_ones] using h
    omega
  have hz0 : InDilateSingle 15 z0 := by
    rw [inDilateSingle_iff]
    refine ⟨by simp [z0, evenIdx_card], by simp [z0, oddIdx_card], ?_, ?_, ?_⟩
    · rw [hlo0, hhi0]; omega
    · rw [hlo0]; dsimp [z0]; omega
    · rw [hhi0]; dsimp [z0]; omega
  have hz : InDilate 15 (z0, z0) := (inDilate_iff 15 (z0, z0)).mpr ⟨hz0, hz0⟩
  obtain ⟨v, hvQ, hvs⟩ := hdec (z0, z0) hz
  have hsum2 : ∑ t : Fin 15, (v t).1.2 = 166 := by
    have := congrArg (fun p : LatticePoint => p.1.2) hvs
    simpa [Prod.fst_sum, Prod.snd_sum, z0] using this
  have hcases : ∀ t : Fin 15, 0 ≤ (v t).1.2 ∧ ((v t).1.2 ≤ 1 ∨ 332 ≤ (v t).1.2) :=
    fun t => Q_lattice_height (v t).1 (hvQ t).1
  by_cases hex : ∃ t : Fin 15, 332 ≤ (v t).1.2
  · obtain ⟨t₀, ht₀⟩ := hex
    have hge : 332 ≤ ∑ t : Fin 15, (v t).1.2 :=
      ht₀.trans (Finset.single_le_sum (fun t _ => (hcases t).1) (Finset.mem_univ t₀))
    omega
  · push Not at hex
    have hle : ∑ t : Fin 15, (v t).1.2 ≤ 15 := by
      calc ∑ t : Fin 15, (v t).1.2 ≤ ∑ _t : Fin 15, (1 : ℤ) :=
            Finset.sum_le_sum fun t _ => (hcases t).2.resolve_right (not_le.mpr (hex t))
        _ = 15 := by simp
    omega

/-! ### Part 5: Exact Ehrhart formula and non-unimodality `h*(26) < h*(25)` and `h*(26) < h*(27)` -/

private lemma card_tuple_sum_eq (n k : ℕ) :
    ((Finset.univ.filter fun f : Fin (n + 1) → Fin (k + 1) =>
      ∑ i : Fin (n + 1), (f i).val = k).card) = (k + n).choose n := by
  induction n generalizing k with
  | zero =>
    have h1 : (Finset.univ.filter fun f : Fin 1 → Fin (k + 1) =>
        ∑ i : Fin 1, (f i).val = k) = {fun _ => ⟨k, Nat.lt_succ_self k⟩} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h; ext i; fin_cases i; exact h
      · rintro rfl; rfl
    rw [h1]; simp
  | succ n ih =>
    have hpart : (Finset.univ.filter fun f : Fin (n + 2) → Fin (k + 1) =>
        ∑ i : Fin (n + 2), (f i).val = k).card =
        ∑ a ∈ Finset.range (k + 1),
          (Finset.univ.filter fun g : Fin (n + 1) → Fin (k - a + 1) =>
            ∑ i : Fin (n + 1), (g i).val = k - a).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun f : Fin (n + 2) → Fin (k + 1) => (f 0).val)
        (t := Finset.range (k + 1))
        (fun f _ => Finset.mem_range.mpr (f 0).isLt)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      refine Finset.card_bij
        (fun f hf => fun i : Fin (n + 1) =>
          ⟨(f i.succ).val, by
            have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hf0 := (Finset.mem_filter.mp hf).2
            rw [Fin.sum_univ_succ, hf0] at hsum
            have hle : (f i.succ).val ≤ ∑ j : Fin (n + 1), (f j.succ).val :=
              Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩) ?_ ?_ ?_
      · intro f hf
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hf0 := (Finset.mem_filter.mp hf).2
        rw [Fin.sum_univ_succ, hf0] at hsum
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro f1 hf1 f2 hf2 heq
        ext i
        refine Fin.cases ?_ ?_ i
        · exact ((Finset.mem_filter.mp hf1).2).trans ((Finset.mem_filter.mp hf2).2).symm
        · intro j
          exact congrArg (fun g : Fin (n + 1) → Fin (k - a + 1) => (g j).val) heq
      · intro g hg
        have hsumg := (Finset.mem_filter.mp hg).2
        refine ⟨Fin.cons ⟨a, by omega⟩ (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
          refine ⟨?_, trivial⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · ext i; simp
    rw [hpart]
    simp_rw [ih]
    have hrev : ∑ a ∈ Finset.range (k + 1), (k - a + n).choose n =
        ∑ j ∈ Finset.range (k + 1), (j + n).choose n := by
      refine Finset.sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)
      · intro a1 ha1 a2 ha2 h
        have h1 := Finset.mem_range.mp ha1; have h2 := Finset.mem_range.mp ha2; omega
      · intro j hj; have hj' := Finset.mem_range.mp hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    clear hrev hpart ih
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      have h1 : k + 1 + n = k + n + 1 := by omega
      have h2 : k + (n + 1) = k + n + 1 := by omega
      have h3 : k + 1 + (n + 1) = (k + n + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + n + 1) n, add_comm]

private abbrev Tuples (k : ℕ) : Finset (Fin 30 → Fin (k + 1)) :=
  Finset.univ.filter fun f => ∑ i : Fin 30, (f i).val = k

private abbrev edgeSumOf {k : ℕ} (f : Fin 30 → Fin (k + 1)) : Fin 30 → ℤ :=
  fun r => ((f (r - 1)).val : ℤ) + ((f r).val : ℤ)

private abbrev BaseSet (k : ℕ) : Finset (Fin 30 → ℤ) :=
  (Tuples k).image edgeSumOf

private lemma edgeSumOf_lam {k : ℕ} (f : Fin 30 → Fin (k + 1)) (i : Fin 30) :
    lamOf (edgeSumOf f) ((f 0).val : ℤ) i = ((f i).val : ℤ) := by
  have hr := real_lam_unique (edgeSumOf f) (fun j => ((f j).val : ℝ)) (fun r => by push_cast; rfl) i
  have : ((lamOf (edgeSumOf f) ((f 0).val : ℤ) i : ℤ) : ℝ) = ((f i).val : ℝ) := by
    simpa [lamOf] using hr.symm
  exact_mod_cast this

private lemma mem_BaseSet_iff (k : ℕ) (v : Fin 30 → ℤ) :
    v ∈ BaseSet k ↔
      (∑ r ∈ EvenIdx, v r = (k : ℤ)) ∧
      (∑ r ∈ OddIdx, v r = (k : ℤ)) ∧
      lowBound v ≤ highBound v := by
  constructor
  · intro hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    have hfsum := (Finset.mem_filter.mp hf).2
    have hsh_eo : ∑ r ∈ EvenIdx, ((f (r - 1)).val : ℤ) = ∑ r ∈ OddIdx, ((f r).val : ℤ) := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        have he := (Finset.mem_filter.mp hr).2
        have hmod := fin30_sub_one_mod2 r
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro r1 _ r2 _ h; exact sub_left_inj.mp h
      · intro r hr
        have ho := (Finset.mem_filter.mp hr).2
        have hmod := fin30_add_one_mod2 r
        exact ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, add_sub_cancel_right r 1⟩
      · intro _ _; rfl
    have hsh_oe : ∑ r ∈ OddIdx, ((f (r - 1)).val : ℤ) = ∑ r ∈ EvenIdx, ((f r).val : ℤ) := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr
        have ho := (Finset.mem_filter.mp hr).2
        have hmod := fin30_sub_one_mod2 r
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro r1 _ r2 _ h; exact sub_left_inj.mp h
      · intro r hr
        have he := (Finset.mem_filter.mp hr).2
        have hmod := fin30_add_one_mod2 r
        exact ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, add_sub_cancel_right r 1⟩
      · intro _ _; rfl
    have hunion : (∑ i ∈ OddIdx, ((f i).val : ℤ)) + (∑ i ∈ EvenIdx, ((f i).val : ℤ)) =
        ∑ i : Fin 30, ((f i).val : ℤ) := by
      rw [← Finset.sum_union oddIdx_disjoint_evenIdx, oddIdx_union_evenIdx]
    have hev : ∑ r ∈ EvenIdx, edgeSumOf f r = (k : ℤ) := by
      rw [Finset.sum_add_distrib, hsh_eo, hunion]; exact_mod_cast hfsum
    have hod : ∑ r ∈ OddIdx, edgeSumOf f r = (k : ℤ) := by
      rw [Finset.sum_add_distrib, hsh_oe, add_comm, hunion]; exact_mod_cast hfsum
    have hbd := (lamOf_nonneg_iff (edgeSumOf f) ((f 0).val : ℤ)).mp
      (fun i => by rw [edgeSumOf_lam f i]; exact Nat.cast_nonneg _)
    exact ⟨hev, hod, hbd.1.trans hbd.2⟩
  · rintro ⟨hev, hod, hlo_hi⟩
    have hbal : ∑ r ∈ EvenIdx, v r = ∑ r ∈ OddIdx, v r := hev.trans hod.symm
    have hnn := (lamOf_nonneg_iff v (lowBound v)).mpr ⟨le_rfl, hlo_hi⟩
    have hsum : ∑ i : Fin 30, lamOf v (lowBound v) i = (k : ℤ) := by
      rw [lamOf_sum v _ hbal, hod]
    let f : Fin 30 → Fin (k + 1) := fun i =>
      ⟨(lamOf v (lowBound v) i).toNat, by
        have hle : lamOf v (lowBound v) i ≤ ∑ j : Fin 30, lamOf v (lowBound v) j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
        have := hnn i; omega⟩
    have hfcast : ∀ i : Fin 30, ((f i).val : ℤ) = lamOf v (lowBound v) i :=
      fun i => Int.toNat_of_nonneg (hnn i)
    refine Finset.mem_image.mpr ⟨f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      have h1 : ((∑ i : Fin 30, (f i).val : ℕ) : ℤ) = (k : ℤ) := by
        push_cast; simp_rw [hfcast]; exact hsum
      exact_mod_cast h1
    · ext r; dsimp [edgeSumOf]; rw [hfcast (r - 1), hfcast r, lamOf_pair_sum v _ hbal r]

private lemma fiber_card_BaseSet (k : ℕ) (v : Fin 30 → ℤ) (hv : v ∈ BaseSet k) :
    ((Tuples k).filter fun f => edgeSumOf f = v).card = (highBound v - lowBound v + 1).toNat := by
  obtain ⟨hev, hod, hlo_hi⟩ := (mem_BaseSet_iff k v).mp hv
  have hbal : ∑ r ∈ EvenIdx, v r = ∑ r ∈ OddIdx, v r := hev.trans hod.symm
  rw [show highBound v - lowBound v + 1 = highBound v + 1 - lowBound v by omega,
    ← Int.card_Icc (lowBound v) (highBound v)]
  refine Finset.card_bij (fun f _ => ((f 0).val : ℤ)) ?_ ?_ ?_
  · intro f hf
    have hfv := (Finset.mem_filter.mp hf).2
    have hlam : ∀ i : Fin 30, lamOf v ((f 0).val : ℤ) i = ((f i).val : ℤ) := by
      rw [← hfv]; exact edgeSumOf_lam f
    exact Finset.mem_Icc.mpr ((lamOf_nonneg_iff v ((f 0).val : ℤ)).mp
      (fun i => by rw [hlam i]; exact Nat.cast_nonneg _))
  · intro f1 hf1 f2 hf2 heq0
    have hfv1 := (Finset.mem_filter.mp hf1).2
    have hfv2 := (Finset.mem_filter.mp hf2).2
    ext i
    have h1 : lamOf v ((f1 0).val : ℤ) i = ((f1 i).val : ℤ) := by rw [← hfv1]; exact edgeSumOf_lam f1 i
    have h2 : lamOf v ((f2 0).val : ℤ) i = ((f2 i).val : ℤ) := by rw [← hfv2]; exact edgeSumOf_lam f2 i
    have : ((f1 i).val : ℤ) = ((f2 i).val : ℤ) := by rw [← h1, ← h2, heq0]
    exact_mod_cast this
  · intro t ht
    have hbd := Finset.mem_Icc.mp ht
    have hnn := (lamOf_nonneg_iff v t).mpr hbd
    have hsum : ∑ i : Fin 30, lamOf v t i = (k : ℤ) := by rw [lamOf_sum v t hbal, hod]
    let f : Fin 30 → Fin (k + 1) := fun i =>
      ⟨(lamOf v t i).toNat, by
        have hle : lamOf v t i ≤ ∑ j : Fin 30, lamOf v t j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
        have := hnn i; omega⟩
    have hfcast : ∀ i : Fin 30, ((f i).val : ℤ) = lamOf v t i :=
      fun i => Int.toNat_of_nonneg (hnn i)
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, ?_⟩, ?_⟩
    · have h1 : ((∑ i : Fin 30, (f i).val : ℕ) : ℤ) = (k : ℤ) := by
        push_cast; simp_rw [hfcast]; exact hsum
      exact_mod_cast h1
    · ext r; dsimp [edgeSumOf]; rw [hfcast (r - 1), hfcast r, lamOf_pair_sum v t hbal r]
    · rw [hfcast 0, lamOf_zero]

private abbrev PosEven (k : ℕ) : Finset (Fin 30 → Fin (k + 1)) :=
  (Tuples k).filter fun f => ∀ i ∈ EvenIdx, 1 ≤ (f i).val

private lemma card_BaseSet_add_PosEven (k : ℕ) :
    ((BaseSet k).card : ℤ) + ((PosEven k).card : ℤ) = ((k + 29).choose 29 : ℤ) := by
  have hcompl : (BaseSet k).card =
      ((Tuples k).filter fun f => ¬ ∀ i ∈ EvenIdx, 1 ≤ (f i).val).card := by
    refine Finset.card_bij
      (fun v hv =>
        let h := (mem_BaseSet_iff k v).mp hv
        let hnn := (lamOf_nonneg_iff v (lowBound v)).mpr ⟨le_rfl, h.2.2⟩
        fun i : Fin 30 =>
          ⟨(lamOf v (lowBound v) i).toNat, by
            have hbal : ∑ r ∈ EvenIdx, v r = ∑ r ∈ OddIdx, v r := h.1.trans h.2.1.symm
            have hsum : ∑ j : Fin 30, lamOf v (lowBound v) j = (k : ℤ) := by
              rw [lamOf_sum v _ hbal, h.2.1]
            have hle : lamOf v (lowBound v) i ≤ ∑ j : Fin 30, lamOf v (lowBound v) j :=
              Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
            have := hnn i; omega⟩) ?_ ?_ ?_
    · intro v hv
      have h := (mem_BaseSet_iff k v).mp hv
      have hbal : ∑ r ∈ EvenIdx, v r = ∑ r ∈ OddIdx, v r := h.1.trans h.2.1.symm
      have hnn := (lamOf_nonneg_iff v (lowBound v)).mpr ⟨le_rfl, h.2.2⟩
      have hsum : ∑ j : Fin 30, lamOf v (lowBound v) j = (k : ℤ) := by
        rw [lamOf_sum v _ hbal, h.2.1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h1 : ((∑ i : Fin 30, (lamOf v (lowBound v) i).toNat : ℕ) : ℤ) = (k : ℤ) := by
          push_cast; simp_rw [fun i => Int.toNat_of_nonneg (hnn i)]; exact hsum
        exact_mod_cast h1
      · intro hall
        obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' evenIdx_nonempty
          (fun i : Fin 30 => -altPref v i.val)
        have h1 := hall i₀ hi₀
        have he : i₀.val % 2 = 0 := (Finset.mem_filter.mp hi₀).2
        have hpow : (-1 : ℤ) ^ i₀.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
        have hz : lamOf v (lowBound v) i₀ = 0 := by
          simp only [lamOf, hpow, one_mul, lowBound, heq]; ring
        dsimp at h1; rw [hz] at h1; simp at h1
    · intro v1 hv1 v2 hv2 heq
      have h1 := (mem_BaseSet_iff k v1).mp hv1
      have h2 := (mem_BaseSet_iff k v2).mp hv2
      have hnn1 := (lamOf_nonneg_iff v1 (lowBound v1)).mpr ⟨le_rfl, h1.2.2⟩
      have hnn2 := (lamOf_nonneg_iff v2 (lowBound v2)).mpr ⟨le_rfl, h2.2.2⟩
      have hlam_eq : ∀ i : Fin 30, lamOf v1 (lowBound v1) i = lamOf v2 (lowBound v2) i := by
        intro i
        have := congrArg (fun f : Fin 30 → Fin (k + 1) => ((f i).val : ℤ)) heq
        dsimp at this
        rwa [Int.toNat_of_nonneg (hnn1 i), Int.toNat_of_nonneg (hnn2 i)] at this
      ext r
      rw [← lamOf_pair_sum v1 (lowBound v1) (h1.1.trans h1.2.1.symm) r,
        ← lamOf_pair_sum v2 (lowBound v2) (h2.1.trans h2.2.1.symm) r,
        hlam_eq (r - 1), hlam_eq r]
    · intro f hf
      have hfT := (Finset.mem_filter.mp hf).1
      have hnotall := (Finset.mem_filter.mp hf).2
      push Not at hnotall
      obtain ⟨i₀, hi₀, hlt1⟩ := hnotall
      have hfi0 : (f i₀).val = 0 := by omega
      let v := edgeSumOf f
      have hvB : v ∈ BaseSet k := Finset.mem_image.mpr ⟨f, hfT, rfl⟩
      have hbd := (lamOf_nonneg_iff v ((f 0).val : ℤ)).mp
        (fun i => by rw [edgeSumOf_lam f i]; exact Nat.cast_nonneg _)
      have hlow_eq : lowBound v = ((f 0).val : ℤ) := by
        apply le_antisymm hbd.1
        have he : i₀.val % 2 = 0 := (Finset.mem_filter.mp hi₀).2
        have hpow : (-1 : ℤ) ^ i₀.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
        have h0 := edgeSumOf_lam f i₀
        simp only [lamOf, hpow, one_mul, hfi0, Nat.cast_zero] at h0
        have hle : -altPref v i₀.val ≤ lowBound v :=
          Finset.le_sup' (fun i : Fin 30 => -altPref v i.val) hi₀
        linarith
      refine ⟨v, hvB, ?_⟩
      ext i; dsimp
      rw [hlow_eq, edgeSumOf_lam f i, Int.toNat_natCast]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Tuples k) (p := fun f => ∀ i ∈ EvenIdx, 1 ≤ (f i).val)
  rw [card_tuple_sum_eq 29 k] at hsplit
  rw [hcompl]
  exact_mod_cast (add_comm _ _).trans hsplit

private lemma card_PosEven_eq (k : ℕ) :
    (PosEven k).card = if k < 15 then 0 else (k + 14).choose 29 := by
  by_cases hk15 : k < 15
  · rw [if_pos hk15]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_)
    have hfT := (Finset.mem_filter.mp hf).1
    have hge1 := (Finset.mem_filter.mp hf).2
    have hfsum := (Finset.mem_filter.mp hfT).2
    have h15 : 15 ≤ ∑ i : Fin 30, (f i).val := by
      calc 15 = ∑ _i ∈ EvenIdx, 1 := by simp [evenIdx_card]
        _ ≤ ∑ i ∈ EvenIdx, (f i).val := Finset.sum_le_sum hge1
        _ ≤ ∑ i : Fin 30, (f i).val := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  · rw [if_neg hk15]
    have hsub : k - 15 + 29 = k + 14 := by omega
    rw [← hsub, ← card_tuple_sum_eq 29 (k - 15)]
    refine Finset.card_bij
      (fun f hf => fun i : Fin 30 =>
        ⟨if i.val % 2 = 0 then (f i).val - 1 else (f i).val, by
          have hfT := (Finset.mem_filter.mp hf).1
          have hge1 := (Finset.mem_filter.mp hf).2
          have hfsum := (Finset.mem_filter.mp hfT).2
          have hsum_even : 15 ≤ ∑ j ∈ EvenIdx, (f j).val := by
            calc 15 = ∑ _j ∈ EvenIdx, 1 := by simp [evenIdx_card]
              _ ≤ ∑ j ∈ EvenIdx, (f j).val := Finset.sum_le_sum hge1
          have hsplit : ∑ j : Fin 30, (f j).val =
              (∑ j ∈ EvenIdx, (f j).val) + (∑ j ∈ OddIdx, (f j).val) := by
            rw [← Finset.sum_union evenIdx_disjoint_oddIdx, evenIdx_union_oddIdx]
          split_ifs with he
          · have hi : i ∈ EvenIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
            have hle : (f i).val + 14 ≤ ∑ j ∈ EvenIdx, (f j).val := by
              have hrem : 14 ≤ ∑ j ∈ EvenIdx.erase i, (f j).val := by
                have hc : (EvenIdx.erase i).card = 14 := by
                  rw [Finset.card_erase_of_mem hi, evenIdx_card]
                calc 14 = ∑ _j ∈ EvenIdx.erase i, 1 := by simp [hc]
                  _ ≤ ∑ j ∈ EvenIdx.erase i, (f j).val :=
                      Finset.sum_le_sum fun j hj => hge1 j (Finset.mem_of_mem_erase hj)
              rw [← Finset.add_sum_erase _ _ hi]; omega
            omega
          · have hi : i ∈ OddIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
            have hle : (f i).val ≤ ∑ j ∈ OddIdx, (f j).val :=
              Finset.single_le_sum (f := fun j : Fin 30 => (f j).val) (fun _ _ => Nat.zero_le _) hi
            omega⟩) ?_ ?_ ?_
    · intro f hf
      have hfT := (Finset.mem_filter.mp hf).1
      have hge1 := (Finset.mem_filter.mp hf).2
      have hfsum := (Finset.mem_filter.mp hfT).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (∑ i : Fin 30, if i.val % 2 = 0 then (f i).val - 1 else (f i).val) + 15 =
          ∑ i : Fin 30, (f i).val := by
        have h15 : (15 : ℕ) = ∑ i : Fin 30, if i.val % 2 = 0 then 1 else 0 := by
          rw [← Finset.sum_filter]; simp [evenIdx_card]
        rw [h15, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with he
        · have := hge1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩); omega
        · omega
      rw [hfsum] at h1
      exact Nat.eq_sub_of_add_eq h1
    · intro f1 hf1 f2 hf2 heq
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      ext i
      have hi := congrArg (fun g : Fin 30 → Fin (k - 15 + 1) => (g i).val) heq
      dsimp at hi
      split_ifs at hi with he
      · have ha := h1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
        have hb := h2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
        omega
      · exact hi
    · intro g hg
      have hgsum := (Finset.mem_filter.mp hg).2
      let f : Fin 30 → Fin (k + 1) := fun i =>
        ⟨if i.val % 2 = 0 then (g i).val + 1 else (g i).val, by
          have := (g i).isLt; split_ifs <;> omega⟩
      refine ⟨f, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, ?_⟩
        · have h15 : (15 : ℕ) = ∑ i : Fin 30, if i.val % 2 = 0 then 1 else 0 := by
            rw [← Finset.sum_filter]; simp [evenIdx_card]
          have hsum_f : ∑ i : Fin 30, (f i).val = (∑ i : Fin 30, (g i).val) + 15 := by
            calc ∑ i : Fin 30, (f i).val
                = ∑ i : Fin 30, ((g i).val + if i.val % 2 = 0 then 1 else 0) :=
                    Finset.sum_congr rfl fun i _ => by dsimp [f]; split_ifs <;> omega
              _ = (∑ i : Fin 30, (g i).val) + ∑ i : Fin 30, if i.val % 2 = 0 then 1 else 0 :=
                    Finset.sum_add_distrib
              _ = (∑ i : Fin 30, (g i).val) + 15 := by rw [← h15]
          rw [hsum_f, hgsum]; omega
        · intro i hi
          have he := (Finset.mem_filter.mp hi).2
          simp [f, he]
      · ext i; dsimp [f]; split_ifs <;> omega

private def fastChoose (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

private lemma fastChoose_eq (n k : ℕ) (h : k ≤ n) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

private def LQ (k : ℕ) : ℤ :=
  ((k : ℤ) + 1) * (fastChoose (k + 29) 29 : ℤ) +
    if k < 15 then 0 else (331 - (k : ℤ)) * (fastChoose (k + 14) 29 : ℤ)

private lemma ncard_inDilateSingle (k : ℕ) :
    ({z : SingleLattice | InDilateSingle k z}.ncard : ℤ) = LQ k := by
  have hsum_fibers : ∑ v ∈ BaseSet k, (highBound v - lowBound v + 1) = ((k + 29).choose 29 : ℤ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Tuples k) (t := BaseSet k) (f := edgeSumOf)
      (fun f hf => Finset.mem_image.mpr ⟨f, hf, rfl⟩)
    rw [card_tuple_sum_eq 29 k] at h1
    have h2 : ((k + 29).choose 29 : ℤ) =
        ∑ v ∈ BaseSet k, ((((Tuples k).filter fun f => edgeSumOf f = v).card : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [h2]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [fiber_card_BaseSet k v hv]
    have hlo_hi := ((mem_BaseSet_iff k v).mp hv).2.2
    exact (Int.toNat_of_nonneg (by omega)).symm
  let LatticeFin : Finset SingleLattice :=
    (BaseSet k).sigma (fun v => Finset.Icc (332 * lowBound v) (332 * highBound v + (k : ℤ)))
      |>.map ⟨fun p => (p.1, p.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
  have hset_eq : {z : SingleLattice | InDilateSingle k z} = (LatticeFin : Set SingleLattice) := by
    ext ⟨v, h⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, LatticeFin, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_Icc, inDilateSingle_iff]
    constructor
    · rintro ⟨hev, hod, hlo_hi, hlo, hhi⟩
      exact ⟨⟨v, h⟩, ⟨(mem_BaseSet_iff k v).mpr ⟨hev, hod, hlo_hi⟩, hlo, hhi⟩, rfl⟩
    · rintro ⟨⟨v', h'⟩, ⟨hv', hlo, hhi⟩, heq⟩
      have hv : v' = v := congrArg Prod.fst heq
      have hh : h' = h := congrArg Prod.snd heq
      subst hv; subst hh
      obtain ⟨hev, hod, hlo_hi⟩ := (mem_BaseSet_iff k v').mp hv'
      exact ⟨hev, hod, hlo_hi, hlo, hhi⟩
  rw [hset_eq, Set.ncard_coe_finset]
  have hcard_L : (LatticeFin.card : ℤ) =
      ∑ v ∈ BaseSet k, (332 * (highBound v - lowBound v) + (k : ℤ) + 1) := by
    rw [Finset.card_map, Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun v hv => ?_
    have hlo_hi := ((mem_BaseSet_iff k v).mp hv).2.2
    rw [Int.card_Icc]
    have hnn : 0 ≤ 332 * highBound v + (k : ℤ) + 1 - 332 * lowBound v := by omega
    rw [Int.toNat_of_nonneg hnn]
    ring
  rw [hcard_L]
  have hBase_card := card_BaseSet_add_PosEven k
  have hsum_diff : ∑ v ∈ BaseSet k, (highBound v - lowBound v) = ((PosEven k).card : ℤ) := by
    have : ∑ v ∈ BaseSet k, (highBound v - lowBound v) + ((BaseSet k).card : ℤ) =
        ∑ v ∈ BaseSet k, (highBound v - lowBound v + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [hsum_fibers, hBase_card]
  have hcalc : ∑ v ∈ BaseSet k, (332 * (highBound v - lowBound v) + (k : ℤ) + 1) =
      332 * ((PosEven k).card : ℤ) + ((k : ℤ) + 1) * ((BaseSet k).card : ℤ) := by
    calc ∑ v ∈ BaseSet k, (332 * (highBound v - lowBound v) + (k : ℤ) + 1)
        = (∑ v ∈ BaseSet k, 332 * (highBound v - lowBound v)) +
            (∑ _v ∈ BaseSet k, ((k : ℤ) + 1)) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 332 * (∑ v ∈ BaseSet k, (highBound v - lowBound v)) +
            ((k : ℤ) + 1) * ((BaseSet k).card : ℤ) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = 332 * ((PosEven k).card : ℤ) + ((k : ℤ) + 1) * ((BaseSet k).card : ℤ) := by
            rw [hsum_diff]
  rw [hcalc]
  have hBase_eq : ((BaseSet k).card : ℤ) = ((k + 29).choose 29 : ℤ) - ((PosEven k).card : ℤ) := by linarith
  rw [hBase_eq, card_PosEven_eq k, LQ, fastChoose_eq (k + 29) 29 (by omega)]
  by_cases hk15 : k < 15
  · rw [if_pos hk15, if_pos hk15]; push_cast; ring
  · rw [if_neg hk15, if_neg hk15, fastChoose_eq (k + 14) 29 (by omega)]; ring

private lemma ncard_inDilate (k : ℕ) :
    ({z : LatticePoint | InDilate k z}.ncard : ℤ) = (LQ k) ^ 2 := by
  have hset : {z : LatticePoint | InDilate k z} =
      {z : SingleLattice | InDilateSingle k z} ×ˢ {z : SingleLattice | InDilateSingle k z} := by
    ext ⟨z1, z2⟩; exact inDilate_iff k (z1, z2)
  rw [hset, Set.ncard_prod]
  push_cast
  rw [ncard_inDilateSingle k, sq]

private def starFormula (r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - k) * (fastChoose 59 (r - k) : ℤ) * (LQ k) ^ 2

private lemma starCoefficient_eq (r : ℕ) (hr : r ≤ 59) : starCoefficient r = starFormula r := by
  simp only [starCoefficient, starFormula, ncard_inDilate]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [fastChoose_eq 59 (r - k) (by omega)]

private lemma part5_nonunimodal :
    starCoefficient 26 < starCoefficient 25 ∧ starCoefficient 26 < starCoefficient 27 := by
  rw [starCoefficient_eq 25 (by decide), starCoefficient_eq 26 (by decide),
    starCoefficient_eq 27 (by decide)]
  decide

end OMA.P_arxiv_2608_21507

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21507.main :=
  ⟨OMA.P_arxiv_2608_21507.part1_finrank,
   OMA.P_arxiv_2608_21507.part2_extremePoints,
   OMA.P_arxiv_2608_21507.part3_very_ample,
   OMA.P_arxiv_2608_21507.part4_not_idp,
   OMA.P_arxiv_2608_21507.part5_nonunimodal⟩
