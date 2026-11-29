import OMAStatements.S_oeis_a371835
import Mathlib

/-!
# Proof of OEIS A371835

Proves Sela Fried's two closed forms for `T n k`, the number of lattice points
`(x, y, z) ∈ ℤ³` with `|x| + |y| + |z| ≤ n` and `max(|x|, |y|, |z|) ≤ k`:
- For `(n - 2)/3 ≤ k ≤ n/2`, no point in the octahedron `|x| + |y| + |z| ≤ n` has all
  three coordinates exceeding `k`, so inclusion-exclusion gives
  `T(n, k) = |S(n)| - 3 |E₁(n, k)| + 3 |E₁(n, k) ∩ E₂(n, k)|`.
- For `(n - 1)/2 ≤ k ≤ n`, no point in the octahedron has two coordinates exceeding `k`,
  so `T(n, k) = |S(n)| - 3 |E₁(n, k)|`.
-/

namespace OMA.A371835Proof

open OMA.S_oeis_a371835

private noncomputable def box (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

private noncomputable def oct (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box n).filter (fun v => |v.1| + |v.2.1| + |v.2.2| ≤ n)

private noncomputable def exceed1 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (oct n).filter (fun v => (k : ℤ) < |v.1|)

private noncomputable def exceed2 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (oct n).filter (fun v => (k : ℤ) < |v.2.1|)

private noncomputable def exceed3 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (oct n).filter (fun v => (k : ℤ) < |v.2.2|)

private lemma mem_oct {n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ oct n ↔ |v.1| + |v.2.1| + |v.2.2| ≤ n := by
  simp only [oct, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    have hv1 := abs_nonneg v.1
    have hv2 := abs_nonneg v.2.1
    have hv3 := abs_nonneg v.2.2
    have h1 : |v.1| ≤ n := by omega
    have h2 : |v.2.1| ≤ n := by omega
    have h3 : |v.2.2| ≤ n := by omega
    rw [abs_le] at h1 h2 h3
    exact ⟨⟨h1, h2, h3⟩, h⟩

private lemma T_eq_card_sdiff (n k : ℕ) :
    T n k = (oct n \ (exceed1 n k ∪ exceed2 n k ∪ exceed3 n k)).card := by
  unfold T
  congr 1
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, exceed1, exceed2, exceed3,
    Finset.mem_filter, oct, box, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma sum_Icc_symm_extend (n : ℕ) (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), f x =
      f (-((n + 1 : ℕ) : ℤ)) + f ((n + 1 : ℕ) : ℤ) +
        ∑ x ∈ Finset.Icc (-(n : ℤ)) n, f x := by
  have h1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
      insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma card_Icc_symm (m : ℤ) (hm : 0 ≤ m) :
    ((Finset.Icc (-m) m).card : ℤ) = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

private lemma sum_Icc_const_symm (n : ℕ) (c : ℤ) :
    ∑ _x ∈ Finset.Icc (-(n : ℤ)) n, c = (2 * (n : ℤ) + 1) * c := by
  rw [Finset.sum_const, nsmul_eq_mul, card_Icc_symm (n : ℤ) (by omega)]

private lemma sum_oct2 (d : ℕ) :
    ∑ x ∈ Finset.Icc (-(d : ℤ)) d, (2 * ((d : ℤ) - |x|) + 1) =
      2 * (d : ℤ) ^ 2 + 2 * d + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_symm_extend]
    have hl : |(-((d + 1 : ℕ) : ℤ))| = ((d + 1 : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hr : |((d + 1 : ℕ) : ℤ)| = ((d + 1 : ℕ) : ℤ) := abs_of_nonneg (by positivity)
    simp only [hl, hr, sub_self, mul_zero, zero_add]
    have hsum : ∑ x ∈ Finset.Icc (-(d : ℤ)) d, (2 * (((d + 1 : ℕ) : ℤ) - |x|) + 1) =
        ∑ x ∈ Finset.Icc (-(d : ℤ)) d, ((2 * ((d : ℤ) - |x|) + 1) + 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [hsum, Finset.sum_add_distrib, ih, sum_Icc_const_symm]
    push_cast
    ring

private lemma sum_oct3 (n : ℕ) :
    3 * ∑ x ∈ Finset.Icc (-(n : ℤ)) n,
        (2 * ((n : ℤ) - |x|) ^ 2 + 2 * ((n : ℤ) - |x|) + 1) =
      4 * (n : ℤ) ^ 3 + 6 * n ^ 2 + 8 * n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_symm_extend]
    have hl : |(-((n + 1 : ℕ) : ℤ))| = ((n + 1 : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hr : |((n + 1 : ℕ) : ℤ)| = ((n + 1 : ℕ) : ℤ) := abs_of_nonneg (by positivity)
    simp only [hl, hr, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    have hsum : ∑ x ∈ Finset.Icc (-(n : ℤ)) n,
          (2 * (((n + 1 : ℕ) : ℤ) - |x|) ^ 2 + 2 * (((n + 1 : ℕ) : ℤ) - |x|) + 1) =
        ∑ x ∈ Finset.Icc (-(n : ℤ)) n,
          ((2 * ((n : ℤ) - |x|) ^ 2 + 2 * ((n : ℤ) - |x|) + 1) +
            (2 * (2 * ((n : ℤ) - |x|) + 1) + 2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    have h2 : ∑ x ∈ Finset.Icc (-(n : ℤ)) n, (2 * (2 * ((n : ℤ) - |x|) + 1) + 2) =
        2 * ∑ x ∈ Finset.Icc (-(n : ℤ)) n, (2 * ((n : ℤ) - |x|) + 1) +
          ∑ _x ∈ Finset.Icc (-(n : ℤ)) n, (2 : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum, Finset.sum_add_distrib, h2, sum_oct2, sum_Icc_const_symm]
    push_cast at ih ⊢
    linear_combination ih

private lemma card_oct2_of_nonneg (d : ℤ) (hd : 0 ≤ d) :
    (((Finset.Icc (-d) d ×ˢ Finset.Icc (-d) d).filter
        (fun p : ℤ × ℤ => |p.1| + |p.2| ≤ d)).card : ℤ) =
      2 * d ^ 2 + 2 * d + 1 := by
  lift d to ℕ using hd
  have heq : (Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d).filter
      (fun p : ℤ × ℤ => |p.1| + |p.2| ≤ d) =
      (Finset.Icc (-(d : ℤ)) d).biUnion
        (fun x => (Finset.Icc (-((d : ℤ) - |x|)) ((d : ℤ) - |x|)).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · rintro ⟨_, hxy⟩
      have hx := abs_nonneg x
      have hy := abs_nonneg y
      refine ⟨x, abs_le.mp (by omega), y, abs_le.mp (by omega), rfl⟩
    · rintro ⟨x', hx', y', hy', h⟩
      change (x', y') = (x, y) at h
      obtain ⟨rfl, rfl⟩ := h
      have hxa := abs_nonneg x
      have hy'' : |y| ≤ d - |x| := abs_le.mpr hy'
      refine ⟨⟨hx', ?_⟩, by omega⟩
      have : |y| ≤ d := by omega
      exact abs_le.mp this
  rw [heq, Finset.card_biUnion]
  · push_cast
    refine (Finset.sum_congr rfl fun x hx => ?_).trans (sum_oct2 d)
    rw [Finset.card_map]
    simp only [Finset.mem_Icc] at hx
    have hdx : 0 ≤ (d : ℤ) - |x| := by have := abs_le.mpr hx; omega
    exact card_Icc_symm ((d : ℤ) - |x|) hdx
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨y1, _, h1⟩
    rcases h2 with ⟨y2, _, h2⟩
    change (x, y1) = p at h1
    change (y, y2) = p at h2
    exact hxy (Prod.mk.inj (h1.trans h2.symm)).1

private lemma card_oct (n : ℕ) :
    3 * ((oct n).card : ℤ) = 4 * (n : ℤ) ^ 3 + 6 * n ^ 2 + 8 * n + 3 := by
  have heq : oct n = (Finset.Icc (-(n : ℤ)) n).biUnion
      (fun x => ((Finset.Icc (-((n : ℤ) - |x|)) ((n : ℤ) - |x|) ×ˢ
          Finset.Icc (-((n : ℤ) - |x|)) ((n : ℤ) - |x|)).filter
        (fun p : ℤ × ℤ => |p.1| + |p.2| ≤ (n : ℤ) - |x|)).map
        ⟨fun p => (x, p.1, p.2), fun _ _ h => by
          have h1 := (Prod.mk.inj h).2
          exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h1).2⟩) := by
    ext ⟨x, y, z⟩
    rw [mem_oct]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · intro h
      have hx := abs_nonneg x
      have hy := abs_nonneg y
      have hz := abs_nonneg z
      refine ⟨x, abs_le.mp (by omega), (y, z), ⟨⟨abs_le.mp (by dsimp only; omega),
        abs_le.mp (by dsimp only; omega)⟩, by dsimp only; omega⟩, rfl⟩
    · rintro ⟨x', _, ⟨y', z'⟩, ⟨_, hsum⟩, h⟩
      change (x', y', z') = (x, y, z) at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      dsimp only at hsum
      omega
  rw [heq, Finset.card_biUnion]
  · push_cast
    rw [Finset.sum_congr rfl fun x hx => ?_]
    · exact sum_oct3 n
    · rw [Finset.card_map]
      simp only [Finset.mem_Icc] at hx
      exact card_oct2_of_nonneg ((n : ℤ) - |x|) (by have := abs_le.mpr hx; omega)
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨p1, _, h1⟩
    rcases h2 with ⟨p2, _, h2⟩
    change (x, p1.1, p1.2) = p at h1
    change (y, p2.1, p2.2) = p at h2
    exact hxy (Prod.mk.inj (h1.trans h2.symm)).1

private lemma sum_exceed1_aux (m : ℕ) :
    3 * ∑ j ∈ Finset.range m, (2 * (j : ℤ) ^ 2 + 2 * j + 1) = 2 * (m : ℤ) ^ 3 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast at ih ⊢
    linear_combination ih

private lemma card_exceed1 (n k : ℕ) (hk : k ≤ n) :
    3 * ((exceed1 n k).card : ℤ) = 2 * (2 * ((n : ℤ) - k) ^ 3 + ((n : ℤ) - k)) := by
  let pos := (exceed1 n k).filter (fun v => (0 : ℤ) < v.1)
  let neg := (exceed1 n k).filter (fun v => v.1 < 0)
  have hunion : exceed1 n k = pos ∪ neg := by
    ext v
    simp only [pos, neg, Finset.mem_union, Finset.mem_filter, exceed1]
    constructor
    · intro h
      rcases lt_trichotomy v.1 0 with hlt | heq | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exfalso; rw [heq, abs_zero] at h; omega
      · exact Or.inl ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [pos, neg, Finset.mem_filter] at hv1 hv2
    omega
  have hsymm : pos.card = neg.card := by
    refine Finset.card_bij (fun v _ => (-v.1, v.2.1, v.2.2)) ?_ ?_ ?_
    · intro v hv
      simp only [pos, neg, exceed1, Finset.mem_filter, mem_oct] at hv ⊢
      rw [abs_neg]
      exact ⟨⟨hv.1.1, hv.1.2⟩, by omega⟩
    · intro v1 _ v2 _ h
      have h1 : -v1.1 = -v2.1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (by omega) (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2)
    · intro v hv
      refine ⟨(-v.1, v.2.1, v.2.2), ?_, ?_⟩
      · simp only [pos, neg, exceed1, Finset.mem_filter, mem_oct] at hv ⊢
        rw [abs_neg]
        exact ⟨⟨hv.1.1, hv.1.2⟩, by omega⟩
      · ext <;> simp
  have hpos_eq : pos = (Finset.range (n - k)).biUnion
      (fun j => ((Finset.Icc (-(j : ℤ)) j ×ˢ Finset.Icc (-(j : ℤ)) j).filter
        (fun p : ℤ × ℤ => |p.1| + |p.2| ≤ j)).map
        ⟨fun p => ((n : ℤ) - j, p.1, p.2), fun _ _ h => by
          have h1 := (Prod.mk.inj h).2
          exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h1).2⟩) := by
    ext ⟨x, y, z⟩
    simp only [pos, exceed1, Finset.mem_filter, mem_oct, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hsum, hkx⟩, hx0⟩
      have hy0 := abs_nonneg y
      have hz0 := abs_nonneg z
      rw [abs_of_pos hx0] at hkx hsum
      have hxk : (k : ℤ) + 1 ≤ x := by omega
      have hxn : x ≤ n := by omega
      have hj_eq : ((n - x.toNat : ℕ) : ℤ) = (n : ℤ) - x := by omega
      have hy_bd : |y| ≤ ((n - x.toNat : ℕ) : ℤ) := by omega
      have hz_bd : |z| ≤ ((n - x.toNat : ℕ) : ℤ) := by omega
      have hyz_bd : |y| + |z| ≤ ((n - x.toNat : ℕ) : ℤ) := by omega
      refine ⟨n - x.toNat, by omega, (y, z), ⟨⟨abs_le.mp (by dsimp only; exact hy_bd),
        abs_le.mp (by dsimp only; exact hz_bd)⟩, by dsimp only; exact hyz_bd⟩, ?_⟩
      change ((n : ℤ) - ↑(n - x.toNat), y, z) = (x, y, z)
      exact Prod.ext (by omega) rfl
    · rintro ⟨j, hj, ⟨y', z'⟩, ⟨_, hsum⟩, h⟩
      change ((n : ℤ) - j, y', z') = (x, y, z) at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      dsimp only at hsum
      have hx0 : 0 < (n : ℤ) - j := by omega
      rw [abs_of_pos hx0]
      exact ⟨⟨by omega, by omega⟩, hx0⟩
  have hpos_card : 3 * (pos.card : ℤ) = 2 * ((n : ℤ) - k) ^ 3 + ((n : ℤ) - k) := by
    rw [hpos_eq, Finset.card_biUnion]
    · push_cast
      rw [Finset.sum_congr rfl fun j _ => ?_]
      · have h := sum_exceed1_aux (n - k)
        have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
        rw [hnk] at h
        exact h
      · rw [Finset.card_map]
        exact card_oct2_of_nonneg (j : ℤ) (by positivity)
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨p1, _, h1⟩
      rcases h2 with ⟨p2, _, h2⟩
      change ((n : ℤ) - i, p1.1, p1.2) = p at h1
      change ((n : ℤ) - j, p2.1, p2.2) = p at h2
      have h12 : (n : ℤ) - i = (n : ℤ) - j := (Prod.mk.inj (h1.trans h2.symm)).1
      exact hij (by omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hsymm]
  push_cast
  omega

private lemma card_exceed_perm (n k : ℕ) :
    (exceed1 n k).card = (exceed2 n k).card ∧
      (exceed1 n k).card = (exceed3 n k).card := by
  constructor
  · refine Finset.card_bij (fun v _ => (v.2.1, v.1, v.2.2)) ?_ ?_ ?_
    · intro v hv
      simp only [exceed1, exceed2, Finset.mem_filter, mem_oct] at hv ⊢
      exact ⟨by omega, hv.2⟩
    · intro v1 _ v2 _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.ext h1 (Prod.mk.inj h2).2)
    · intro v hv
      refine ⟨(v.2.1, v.1, v.2.2), ?_, ?_⟩
      · simp only [exceed1, exceed2, Finset.mem_filter, mem_oct] at hv ⊢
        exact ⟨by omega, hv.2⟩
      · ext <;> simp
  · refine Finset.card_bij (fun v _ => (v.2.2, v.2.1, v.1)) ?_ ?_ ?_
    · intro v hv
      simp only [exceed1, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
      exact ⟨by omega, hv.2⟩
    · intro v1 _ v2 _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).2 (Prod.ext (Prod.mk.inj h2).1 h1)
    · intro v hv
      refine ⟨(v.2.2, v.2.1, v.1), ?_, ?_⟩
      · simp only [exceed1, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
        exact ⟨by omega, hv.2⟩
      · ext <;> simp

private lemma card_inter_perm (n k : ℕ) :
    (exceed1 n k ∩ exceed2 n k).card = (exceed2 n k ∩ exceed3 n k).card ∧
      (exceed1 n k ∩ exceed2 n k).card = (exceed1 n k ∩ exceed3 n k).card := by
  constructor
  · refine Finset.card_bij (fun v _ => (v.2.2, v.1, v.2.1)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_inter, exceed1, exceed2, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
      exact ⟨⟨by omega, hv.1.2⟩, ⟨by omega, hv.2.2⟩⟩
    · intro v1 _ v2 _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.ext (Prod.mk.inj h2).2 h1)
    · intro v hv
      refine ⟨(v.2.1, v.2.2, v.1), ?_, ?_⟩
      · simp only [Finset.mem_inter, exceed1, exceed2, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
        exact ⟨⟨by omega, hv.1.2⟩, ⟨by omega, hv.2.2⟩⟩
      · ext <;> simp
  · refine Finset.card_bij (fun v _ => (v.1, v.2.2, v.2.1)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_inter, exceed1, exceed2, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
      exact ⟨⟨by omega, hv.1.2⟩, ⟨by omega, hv.2.2⟩⟩
    · intro v1 _ v2 _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext h1 (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
    · intro v hv
      refine ⟨(v.1, v.2.2, v.2.1), ?_, ?_⟩
      · simp only [Finset.mem_inter, exceed1, exceed2, exceed3, Finset.mem_filter, mem_oct] at hv ⊢
        exact ⟨⟨by omega, hv.1.2⟩, ⟨by omega, hv.2.2⟩⟩
      · ext <;> simp

private lemma sum_L (s : ℕ) :
    ∑ v ∈ Finset.range (s + 1), (2 * ((s : ℤ) - v) + 1) = ((s : ℤ) + 1) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hsum : ∑ v ∈ Finset.range (s + 1), (2 * (((s + 1 : ℕ) : ℤ) - v) + 1) =
        ∑ v ∈ Finset.range (s + 1), ((2 * ((s : ℤ) - v) + 1) + 2) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast
      ring
    rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma sum_D (r : ℕ) :
    6 * ∑ u ∈ Finset.range (r + 1), (((r : ℤ) - u) + 1) ^ 2 =
      ((r : ℤ) + 1) * (r + 2) * (2 * r + 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hsum : ∑ u ∈ Finset.range (r + 1), ((((r + 1 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ)) + 1) ^ 2 =
        ∑ u ∈ Finset.range (r + 1), (((r : ℤ) - u) + 1) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      push_cast
      ring
    rw [hsum, mul_add, ih]
    push_cast
    ring

private lemma card_exceed1_inter_exceed2 (n k : ℕ) (hk : 2 * k ≤ n) :
    3 * ((exceed1 n k ∩ exceed2 n k).card : ℤ) =
      2 * ((n : ℤ) - 2 * k - 1) * ((n : ℤ) - 2 * k) * (2 * ((n : ℤ) - 2 * k) - 1) := by
  by_cases ht : n - 2 * k < 2
  · have hempty : exceed1 n k ∩ exceed2 n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_inter, exceed1, exceed2, Finset.mem_filter, mem_oct] at hv
      have := abs_nonneg v.2.2
      omega
    rw [hempty, Finset.card_empty]
    have hcases : (n : ℤ) - 2 * k = 0 ∨ (n : ℤ) - 2 * k = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  · have ht2 : 2 ≤ n - 2 * k := by omega
    let r := n - 2 * k - 2
    have hr_eq : (r : ℤ) + 2 = (n : ℤ) - 2 * k := by omega
    let q (sx sy : ℤ) := (exceed1 n k ∩ exceed2 n k).filter
      (fun v => 0 < sx * v.1 ∧ 0 < sy * v.2.1)
    have hq_eq : ∀ sx sy : ℤ, sx = 1 ∨ sx = -1 → sy = 1 ∨ sy = -1 →
        (q sx sy).card = (q 1 1).card := by
      intro sx sy hsx hsy
      refine Finset.card_bij (fun v _ => (sx * v.1, sy * v.2.1, v.2.2)) ?_ ?_ ?_
      · intro v hv
        simp only [q, Finset.mem_filter, Finset.mem_inter, exceed1, exceed2, mem_oct] at hv ⊢
        rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
          simp only [one_mul, neg_mul, abs_neg, mul_pos_iff_of_pos_left, zero_lt_one] at * <;>
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> omega
      · intro v1 _ v2 _ h
        have h1 : sx * v1.1 = sx * v2.1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        have h21 : sy * v1.2.1 = sy * v2.2.1 := (Prod.mk.inj h2).1
        have h22 : v1.2.2 = v2.2.2 := (Prod.mk.inj h2).2
        rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
          exact Prod.ext (by omega) (Prod.ext (by omega) h22)
      · intro v hv
        refine ⟨(sx * v.1, sy * v.2.1, v.2.2), ?_, ?_⟩
        · simp only [q, Finset.mem_filter, Finset.mem_inter, exceed1, exceed2, mem_oct] at hv ⊢
          rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
            simp only [one_mul, neg_mul, abs_neg] at * <;>
            refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> omega
        · rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
            ext <;> simp <;> ring
    have hpart : exceed1 n k ∩ exceed2 n k =
        (q 1 1 ∪ q 1 (-1)) ∪ (q (-1) 1 ∪ q (-1) (-1)) := by
      ext v
      simp only [q, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, exceed1, exceed2]
      constructor
      · intro hv
        have hx0 : v.1 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hv; omega
        have hy0 : v.2.1 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hv; omega
        rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
        · exact Or.inr (Or.inr ⟨hv, by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨hv, by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨hv, by omega, by omega⟩)
        · exact Or.inl (Or.inl ⟨hv, by omega, by omega⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    have hq11 : q 1 1 = (Finset.range (r + 1)).biUnion (fun u =>
        (Finset.range (r - u + 1)).biUnion (fun v =>
          (Finset.Icc (-((r : ℤ) - u - v)) ((r : ℤ) - u - v)).map
            ⟨fun z => ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v, z), fun _ _ h =>
              (Prod.mk.inj (Prod.mk.inj h).2).2⟩)) := by
      ext ⟨x, y, z⟩
      simp only [q, one_mul, Finset.mem_filter, Finset.mem_inter, exceed1, exceed2, mem_oct,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hsum, hkx⟩, ⟨_, hky⟩⟩, hx0, hy0⟩
        rw [abs_of_pos hx0] at hkx hsum
        rw [abs_of_pos hy0] at hky hsum
        have hzz := abs_nonneg z
        have hr_def : (r : ℤ) = (n : ℤ) - 2 * k - 2 := by omega
        refine ⟨(x - k - 1).toNat, by omega, (y - k - 1).toNat, by omega, z, ?_, ?_⟩
        · have hz : |z| ≤ (r : ℤ) - (x - k - 1).toNat - (y - k - 1).toNat := by omega
          exact abs_le.mp hz
        · change ((k : ℤ) + 1 + ↑(x - k - 1).toNat, (k : ℤ) + 1 + ↑(y - k - 1).toNat, z) = (x, y, z)
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, trivial⟩
      · rintro ⟨u, hu, v, hv, z', hz', h⟩
        change ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v, z') = (x, y, z) at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hx0 : 0 < (k : ℤ) + 1 + u := by omega
        have hy0 : 0 < (k : ℤ) + 1 + v := by omega
        have hz'' : |z| ≤ (r : ℤ) - u - v := abs_le.mpr hz'
        rw [abs_of_pos hx0, abs_of_pos hy0]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hx0, hy0⟩
    have hq11_card : 6 * ((q 1 1).card : ℤ) = ((r : ℤ) + 1) * (r + 2) * (2 * r + 3) := by
      rw [hq11, Finset.card_biUnion]
      · push_cast
        have hinner : ∀ u ∈ Finset.range (r + 1),
            (((Finset.range (r - u + 1)).biUnion (fun v =>
              (Finset.Icc (-((r : ℤ) - u - v)) ((r : ℤ) - u - v)).map
                ⟨fun z => ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v, z), fun _ _ h =>
                  (Prod.mk.inj (Prod.mk.inj h).2).2⟩)).card : ℤ) =
            ((r : ℤ) - u + 1) ^ 2 := by
          intro u hu
          rw [Finset.mem_range] at hu
          rw [Finset.card_biUnion]
          · push_cast
            have hterm : ∑ v ∈ Finset.range (r - u + 1),
                (((Finset.Icc (-((r : ℤ) - u - v)) ((r : ℤ) - u - v)).map
                  ⟨fun z => ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v, z), fun _ _ h =>
                    (Prod.mk.inj (Prod.mk.inj h).2).2⟩).card : ℤ) =
                ∑ v ∈ Finset.range (r - u + 1), (2 * (((r - u : ℕ) : ℤ) - v) + 1) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Finset.mem_range] at hv
              rw [Finset.card_map, card_Icc_symm ((r : ℤ) - u - v) (by omega)]
              have hru : ((r - u : ℕ) : ℤ) = (r : ℤ) - u := by omega
              rw [hru]
            rw [hterm, sum_L (r - u)]
            have hru : ((r - u : ℕ) : ℤ) = (r : ℤ) - u := by omega
            rw [hru]
          · intro v1 _ v2 _ hv
            rw [Function.onFun, Finset.disjoint_left]
            intro p h1 h2
            simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨z1, _, h1⟩
            rcases h2 with ⟨z2, _, h2⟩
            change ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v1, z1) = p at h1
            change ((k : ℤ) + 1 + u, (k : ℤ) + 1 + v2, z2) = p at h2
            have h21 : (k : ℤ) + 1 + v1 = (k : ℤ) + 1 + v2 :=
              (Prod.mk.inj (Prod.mk.inj (h1.trans h2.symm)).2).1
            exact hv (by omega)
        rw [Finset.sum_congr rfl hinner]
        exact sum_D r
      · intro u1 _ u2 _ hu
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_map] at h1 h2
        rcases h1 with ⟨v1, _, z1, _, h1⟩
        rcases h2 with ⟨v2, _, z2, _, h2⟩
        change ((k : ℤ) + 1 + u1, (k : ℤ) + 1 + v1, z1) = p at h1
        change ((k : ℤ) + 1 + u2, (k : ℤ) + 1 + v2, z2) = p at h2
        have h1' : (k : ℤ) + 1 + u1 = (k : ℤ) + 1 + u2 := (Prod.mk.inj (h1.trans h2.symm)).1
        exact hu (by omega)
    have hd1 : Disjoint (q 1 1) (q 1 (-1)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [q, Finset.mem_filter] at h1 h2
      omega
    have hd2 : Disjoint (q (-1) 1) (q (-1) (-1)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [q, Finset.mem_filter] at h1 h2
      omega
    have hd3 : Disjoint (q 1 1 ∪ q 1 (-1)) (q (-1) 1 ∪ q (-1) (-1)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [q, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hcard4 : (exceed1 n k ∩ exceed2 n k).card = 4 * (q 1 1).card := by
      rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2,
        hq_eq 1 (-1) (Or.inl rfl) (Or.inr rfl),
        hq_eq (-1) 1 (Or.inr rfl) (Or.inl rfl),
        hq_eq (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
      omega
    rw [hcard4]
    push_cast
    rw [← hr_eq]
    linear_combination 2 * hq11_card

private lemma card_union_three_of_inter_empty {α : Type*} [DecidableEq α]
    (A B C : Finset α) (hABC : A ∩ B ∩ C = ∅) :
    ((A ∪ B ∪ C).card : ℤ) =
      (A.card : ℤ) + B.card + C.card - (A ∩ B).card - (B ∩ C).card - (A ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have h4 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h5 : (A ∩ C) ∩ (B ∩ C) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem] at hABC ⊢
    intro x hx
    simp only [Finset.mem_inter] at hx
    exact hABC x (by simp only [Finset.mem_inter]; exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩)
  rw [h5, Finset.card_empty, add_zero] at h4
  rw [h3, h4] at h1
  omega

private lemma card_sdiff_union_three (n k : ℕ) :
    (T n k : ℤ) + ((exceed1 n k ∪ exceed2 n k ∪ exceed3 n k).card : ℤ) = (oct n).card := by
  rw [T_eq_card_sdiff]
  have hsub : exceed1 n k ∪ exceed2 n k ∪ exceed3 n k ⊆ oct n := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_ <;> exact Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card hsub
  exact_mod_cast h

end OMA.A371835Proof

open OMA.S_oeis_a371835 OMA.A371835Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a371835.main := by
  constructor
  · intro n k hlo hhi
    have hn3k : (n : ℤ) ≤ 3 * k + 2 := by
      have : (n : ℚ) ≤ 3 * k + 2 := by linarith
      exact_mod_cast this
    have h2kn : 2 * k ≤ n := by
      have : 2 * (k : ℚ) ≤ n := by linarith
      exact_mod_cast this
    have hkn : k ≤ n := by omega
    have h123 : exceed1 n k ∩ exceed2 n k ∩ exceed3 n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_inter, exceed1, exceed2, exceed3, Finset.mem_filter, mem_oct] at hv
      omega
    have hinc := card_union_three_of_inter_empty (exceed1 n k) (exceed2 n k) (exceed3 n k) h123
    have hsdiff := card_sdiff_union_three n k
    have hperm1 := card_exceed_perm n k
    have hperm2 := card_inter_perm n k
    have ho := card_oct n
    have he1 := card_exceed1 n k hkn
    have he12 := card_exceed1_inter_exceed2 n k h2kn
    have hT : (T n k : ℤ) = (oct n).card - 3 * (exceed1 n k).card +
        3 * (exceed1 n k ∩ exceed2 n k).card := by
      omega
    linear_combination 3 * hT + ho - 3 * he1 + 3 * he12
  · intro n k hlo hhi
    have hn2k : (n : ℤ) ≤ 2 * k + 1 := by
      have : (n : ℚ) ≤ 2 * k + 1 := by linarith
      exact_mod_cast this
    have h12 : exceed1 n k ∩ exceed2 n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [Finset.mem_inter, exceed1, exceed2, Finset.mem_filter, mem_oct] at hv
      have := abs_nonneg v.2.2
      omega
    have h123 : exceed1 n k ∩ exceed2 n k ∩ exceed3 n k = ∅ := by
      rw [h12, Finset.empty_inter]
    have hinc := card_union_three_of_inter_empty (exceed1 n k) (exceed2 n k) (exceed3 n k) h123
    have hsdiff := card_sdiff_union_three n k
    have hperm1 := card_exceed_perm n k
    have hperm2 := card_inter_perm n k
    have ho := card_oct n
    have he1 := card_exceed1 n k hhi
    have h12c : (exceed1 n k ∩ exceed2 n k).card = 0 := by rw [h12, Finset.card_empty]
    have hT : (T n k : ℤ) = (oct n).card - 3 * (exceed1 n k).card := by
      omega
    linear_combination 3 * hT + ho - 3 * he1
