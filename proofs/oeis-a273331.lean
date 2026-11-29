import OMAStatements.S_oeis_a273331
import Mathlib
namespace OMA.OeisA273331

open OMA.S_oeis_a273331 Finset

def Combine (M : ℕ) (g_in g_out : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  if x.natAbs + y.natAbs < M then g_in x y
  else if x.natAbs = y.natAbs then false
  else if y.natAbs < x.natAbs then
    if 0 < x then g_out (x - M) y else g_out (x + M) y
  else
    if 0 < y then g_out x (y - M) else g_out x (y + M)

lemma Combine_symm {M : ℕ} {g_in g_out : ℤ → ℤ → Bool}
    (hin : (∀ x y : ℤ, g_in (-x) y = g_in x y) ∧
           (∀ x y : ℤ, g_in x (-y) = g_in x y) ∧
           (∀ x y : ℤ, g_in y x = g_in x y))
    (hout : (∀ x y : ℤ, g_out (-x) y = g_out x y) ∧
            (∀ x y : ℤ, g_out x (-y) = g_out x y) ∧
            (∀ x y : ℤ, g_out y x = g_out x y)) :
    (∀ x y : ℤ, Combine M g_in g_out (-x) y = Combine M g_in g_out x y) ∧
    (∀ x y : ℤ, Combine M g_in g_out x (-y) = Combine M g_in g_out x y) ∧
    (∀ x y : ℤ, Combine M g_in g_out y x = Combine M g_in g_out x y) := by
  obtain ⟨hinx, hiny, hins⟩ := hin
  obtain ⟨houtx, houty, houts⟩ := hout
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [Combine, Int.natAbs_neg]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hinx x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [if_pos heq]
      · simp only [if_neg heq]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt]
          by_cases hx : 0 < x
          · simp only [if_pos hx, if_neg (by omega : ¬ (0 < -x))]
            rw [← houtx (x - M) y]; congr 1; omega
          · simp only [if_neg hx, if_pos (by omega : 0 < -x)]
            rw [← houtx (x + M) y]; congr 1; omega
        · simp only [if_neg hylt]
          by_cases hy : 0 < y
          · simp only [if_pos hy]; exact houtx x (y - M)
          · simp only [if_neg hy]; exact houtx x (y + M)
  · intro x y
    simp only [Combine, Int.natAbs_neg]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hiny x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [if_pos heq]
      · simp only [if_neg heq]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt]
          by_cases hx : 0 < x
          · simp only [if_pos hx]; exact houty (x - M) y
          · simp only [if_neg hx]; exact houty (x + M) y
        · simp only [if_neg hylt]
          by_cases hy : 0 < y
          · simp only [if_pos hy, if_neg (by omega : ¬ (0 < -y))]
            rw [← houty x (y - M)]; congr 1; omega
          · simp only [if_neg hy, if_pos (by omega : 0 < -y)]
            rw [← houty x (y + M)]; congr 1; omega
  · intro x y
    simp only [Combine]
    rw [add_comm y.natAbs x.natAbs]
    by_cases hlt : x.natAbs + y.natAbs < M
    · simp only [if_pos hlt]; exact hins x y
    · simp only [if_neg hlt]
      by_cases heq : x.natAbs = y.natAbs
      · simp only [heq, ↓reduceIte]
      · simp only [if_neg heq, if_neg (Ne.symm heq)]
        by_cases hylt : y.natAbs < x.natAbs
        · simp only [if_pos hylt, if_neg (by omega : ¬ (x.natAbs < y.natAbs))]
          by_cases hx : 0 < x
          · simp only [if_pos hx]; exact houts (x - M) y
          · simp only [if_neg hx]; exact houts (x + M) y
        · simp only [if_neg hylt, if_pos (by omega : x.natAbs < y.natAbs)]
          by_cases hy : 0 < y
          · simp only [if_pos hy]; exact houts x (y - M)
          · simp only [if_neg hy]; exact houts x (y + M)

lemma symm_reduce {f g : ℤ → ℤ → Bool}
    (hf : (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y))
    (hg : (∀ x y : ℤ, g (-x) y = g x y) ∧ (∀ x y : ℤ, g x (-y) = g x y) ∧ (∀ x y : ℤ, g y x = g x y))
    (hcone : ∀ x y : ℤ, 0 < x → y.natAbs < x.natAbs → f x y = g x y)
    (hdiag : ∀ x y : ℤ, x.natAbs = y.natAbs → f x y = g x y) :
    ∀ x y : ℤ, f x y = g x y := by
  intro x y
  by_cases hxy : x.natAbs = y.natAbs
  · exact hdiag x y hxy
  · by_cases hlt : y.natAbs < x.natAbs
    · by_cases hx : 0 < x
      · exact hcone x y hx hlt
      · rw [← hf.1 x y, ← hg.1 x y]
        exact hcone (-x) y (by omega) (by simp only [Int.natAbs_neg]; omega)
    · rw [← hf.2.2 x y, ← hg.2.2 x y]
      by_cases hy : 0 < y
      · exact hcone y x hy (by omega)
      · rw [← hf.1 y x, ← hg.1 y x]
        exact hcone (-y) x (by omega) (by simp only [Int.natAbs_neg]; omega)

lemma Combine_right_cone {M : ℕ} {g_in g_out : ℤ → ℤ → Bool} {x y : ℤ}
    (hge : M ≤ x.natAbs + y.natAbs) (hx : 0 < x) (hlt : y.natAbs < x.natAbs) :
    Combine M g_in g_out x y = g_out (x - M) y := by
  simp only [Combine, if_neg (by omega : ¬ (x.natAbs + y.natAbs < M)),
    if_neg (by omega : ¬ (x.natAbs = y.natAbs)), if_pos hlt, if_pos hx]

def nbrSum (f : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (f (x + 1) y).toNat + (f (x - 1) y).toNat + (f x (y + 1)).toNat + (f x (y - 1)).toNat

lemma nbrSum_symm {f : ℤ → ℤ → Bool}
    (hf : (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y)) :
    (∀ x y : ℤ, nbrSum f (-x) y = nbrSum f x y) ∧
    (∀ x y : ℤ, nbrSum f x (-y) = nbrSum f x y) ∧
    (∀ x y : ℤ, nbrSum f y x = nbrSum f x y) := by
  obtain ⟨hx, hy, hs⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro x y; unfold nbrSum
    have h1 : f (-x + 1) y = f (x - 1) y := by rw [← hx (x - 1) y]; congr 1; omega
    have h2 : f (-x - 1) y = f (x + 1) y := by rw [← hx (x + 1) y]; congr 1; omega
    rw [h1, h2, hx, hx]; omega
  · intro x y; unfold nbrSum
    have h3 : f x (-y + 1) = f x (y - 1) := by rw [← hy x (y - 1)]; congr 1; omega
    have h4 : f x (-y - 1) = f x (y + 1) := by rw [← hy x (y + 1)]; congr 1; omega
    rw [hy, hy, h3, h4]; omega
  · intro x y; unfold nbrSum
    rw [hs x (y + 1), hs x (y - 1), hs (x + 1) y, hs (x - 1) y]; omega


def UCount (g : ℤ → ℤ → Bool) (R : ℕ) : ℕ :=
  ∑ p ∈ (@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-(R : ℤ)) (R : ℤ)) ×ˢ
    (@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-(R : ℤ)) (R : ℤ)), (g p.1 p.2).toNat

lemma UCount_widen {g : ℤ → ℤ → Bool} {R1 R2 : ℕ} (hle : R1 ≤ R2)
    (hsupp : ∀ x y : ℤ, R1 < x.natAbs + y.natAbs → g x y = false) :
    UCount g R2 = UCount g R1 := by
  unfold UCount
  symm
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  · intro p _ hnot
    simp only [Finset.mem_product, Finset.mem_Icc] at hnot
    rw [hsupp p.1 p.2 (by omega)]; rfl

lemma UCount_quadrant_decomp {M : ℕ} (hM : 1 ≤ M) {g : ℤ → ℤ → Bool}
    (hsymm : (∀ x y : ℤ, g (-x) y = g x y) ∧
             (∀ x y : ℤ, g x (-y) = g x y) ∧
             (∀ x y : ℤ, g y x = g x y))
    (h0 : g 0 0 = true)
    (hdiag : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → g x y = false) :
    let S := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) ×ˢ
             Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
    let Q := ∑ p ∈ S.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat
    UCount g (M - 1) = 1 + 4 * Q := by
  intro S Q
  have hQR : ∑ p ∈ S.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat = Q := by
    apply Finset.sum_bij (fun p _ => (-p.1, p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      refine ⟨⟨⟨by omega, by omega⟩, hp.1.2⟩, by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(-q.1, q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      refine ⟨⟨⟨by omega, by omega⟩, hq.1.2⟩, by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.1 p.1 p.2).symm
  have hQU : ∑ p ∈ S.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs), (g p.1 p.2).toNat = Q := by
    rw [← hQR]
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.2.2 p.1 p.2).symm
  have hQD : ∑ p ∈ S.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs), (g p.1 p.2).toNat = Q := by
    rw [← hQU]
    apply Finset.sum_bij (fun p _ => (p.1, -p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
      refine ⟨⟨hp.1.1, ⟨by omega, by omega⟩⟩, by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
    · intro p1 _ p2 _ heq; ext <;> simp_all
    · intro q hq
      refine ⟨(q.1, -q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq ⊢
      refine ⟨⟨hq.1.1, ⟨by omega, by omega⟩⟩, by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
    · intro p _; exact congrArg Bool.toNat (hsymm.2.1 p.1 p.2).symm
  have hdiag_sum : ∑ p ∈ S.filter (fun p => p.1.natAbs = p.2.natAbs), (g p.1 p.2).toNat = 1 := by
    have hmem0 : (0, 0) ∈ S.filter (fun p => p.1.natAbs = p.2.natAbs) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S, Int.natAbs_zero]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩
    rw [Finset.sum_eq_single (0, 0)]
    · simp [h0]
    · intro p hp hp0
      simp only [Finset.mem_filter] at hp
      have hne : p.1 ≠ 0 := by
        intro h1; apply hp0; ext
        · exact h1
        · have : p.2.natAbs = 0 := by rw [← hp.2, h1]; rfl
          exact Int.natAbs_eq_zero.mp this
      rw [hdiag p.1 p.2 hne hp.2]; rfl
    · intro h; exact absurd hmem0 h
  unfold UCount
  change ∑ p ∈ S, (g p.1 p.2).toNat = 1 + 4 * Q
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.natAbs = p.2.natAbs), hdiag_sum]
  have hrest : S.filter (fun p => ¬ p.1.natAbs = p.2.natAbs) =
      (S.filter (fun p => p.2.natAbs < p.1.natAbs)) ∪ (S.filter (fun p => p.1.natAbs < p.2.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with hlt | hgt; exact Or.inr ⟨h1, hlt⟩; exact Or.inl ⟨h1, hgt⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  rw [hrest, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  have hLR : S.filter (fun p => p.2.natAbs < p.1.natAbs) =
      (S.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)) ∪
      (S.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; by_cases hp : 0 < p.1; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
  have hUD : S.filter (fun p => p.1.natAbs < p.2.natAbs) =
      (S.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs)) ∪
      (S.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩; by_cases hp : 0 < p.2; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
  rw [hLR, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  rw [hUD, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
  rw [hQR, hQU, hQD]
  omega

lemma UCount_Combine {M : ℕ} (hM : 2 ≤ M) {g gi : ℤ → ℤ → Bool}
    (hsupp : ∀ x y : ℤ, M ≤ x.natAbs + y.natAbs → g x y = false)
    (hisupp : ∀ x y : ℤ, M ≤ x.natAbs + y.natAbs → gi x y = false)
    (hsymm : (∀ x y : ℤ, g (-x) y = g x y) ∧
             (∀ x y : ℤ, g x (-y) = g x y) ∧
             (∀ x y : ℤ, g y x = g x y))
    (hisymm : (∀ x y : ℤ, gi (-x) y = gi x y) ∧
             (∀ x y : ℤ, gi x (-y) = gi x y) ∧
             (∀ x y : ℤ, gi y x = gi x y))
    (h0 : g 0 0 = true)
    (hdiag : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → g x y = false) :
    UCount (Combine M gi g) (2 * M - 1) = UCount gi (M - 1) + 3 * UCount g (M - 1) + 1 := by
  set S1 := Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) ×ˢ
            Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)
  set S2 := Finset.Icc (-((2 * M - 1 : ℕ) : ℤ)) ((2 * M - 1 : ℕ) : ℤ) ×ˢ
            Finset.Icc (-((2 * M - 1 : ℕ) : ℤ)) ((2 * M - 1 : ℕ) : ℤ)
  set H := Combine M gi g
  have hHsymm := Combine_symm (M := M) hisymm hsymm
  have hQ_eq := UCount_quadrant_decomp (M := M) (by omega) hsymm h0 hdiag
  set Q := ∑ p ∈ S1.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (g p.1 p.2).toNat
  change UCount g (M - 1) = 1 + 4 * Q at hQ_eq
  have hsplit : UCount H (2 * M - 1) =
      (∑ p ∈ S2.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat) +
      (∑ p ∈ S2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat) := by
    unfold UCount
    exact (Finset.sum_filter_add_sum_filter_not S2 (fun p => p.1.natAbs + p.2.natAbs < M) _).symm
  have hsum_in : ∑ p ∈ S2.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat =
      UCount gi (M - 1) := by
    have hset : S2.filter (fun p => p.1.natAbs + p.2.natAbs < M) =
        S1.filter (fun p => p.1.natAbs + p.2.natAbs < M) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S1, S2]; omega
    rw [hset]
    have hcongr : ∑ p ∈ S1.filter (fun p => p.1.natAbs + p.2.natAbs < M), (H p.1 p.2).toNat =
        ∑ p ∈ S1.filter (fun p => p.1.natAbs + p.2.natAbs < M), (gi p.1 p.2).toNat := by
      apply Finset.sum_congr rfl; intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [H, Combine, if_pos hp.2]
    rw [hcongr]
    unfold UCount
    rw [← Finset.sum_filter_add_sum_filter_not S1 (fun p => p.1.natAbs + p.2.natAbs < M)]
    have hz : ∑ p ∈ S1.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (gi p.1 p.2).toNat = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hisupp p.1 p.2 (by omega)]; rfl
    omega
  set S2out := S2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M)
  set C := ∑ p ∈ S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs), (H p.1 p.2).toNat
  have hsum_out : ∑ p ∈ S2out, (H p.1 p.2).toNat = 4 * C := by
    have hdiag0 : ∑ p ∈ S2out.filter (fun p => p.1.natAbs = p.2.natAbs), (H p.1 p.2).toNat = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      simp only [Finset.mem_filter, S2out] at hp
      simp only [H, Combine, if_neg hp.1.2, if_pos hp.2]; rfl
    have hCL : ∑ p ∈ S2out.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs), (H p.1 p.2).toNat = C := by
      apply Finset.sum_bij (fun p _ => (-p.1, p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, hp.1.1.2⟩, by simp only [Int.natAbs_neg]; exact hp.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(-q.1, q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, hq.1.1.2⟩, by simp only [Int.natAbs_neg]; exact hq.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.1 p.1 p.2).symm
    have hCU : ∑ p ∈ S2out.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs), (H p.1 p.2).toNat = C := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩, hp.2.1, hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by omega⟩, hq.2.1, hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.2.2 p.1 p.2).symm
    have hCD : ∑ p ∈ S2out.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs), (H p.1 p.2).toNat = C := by
      rw [← hCU]
      apply Finset.sum_bij (fun p _ => (p.1, -p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hp ⊢
        refine ⟨⟨⟨hp.1.1.1, ⟨by omega, by omega⟩⟩, by simp only [Int.natAbs_neg]; exact hp.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hp.2.2⟩
      · intro p1 _ p2 _ heq; ext <;> simp_all
      · intro q hq
        refine ⟨(q.1, -q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S2out, S2] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, ⟨by omega, by omega⟩⟩, by simp only [Int.natAbs_neg]; exact hq.1.2⟩,
          by omega, by simp only [Int.natAbs_neg]; exact hq.2.2⟩
      · intro p _; exact congrArg Bool.toNat (hHsymm.2.1 p.1 p.2).symm
    rw [← Finset.sum_filter_add_sum_filter_not S2out (fun p => p.1.natAbs = p.2.natAbs), hdiag0, zero_add]
    have hrest : S2out.filter (fun p => ¬ p.1.natAbs = p.2.natAbs) =
        (S2out.filter (fun p => p.2.natAbs < p.1.natAbs)) ∪ (S2out.filter (fun p => p.1.natAbs < p.2.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with hlt | hgt; exact Or.inr ⟨h1, hlt⟩; exact Or.inl ⟨h1, hgt⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    rw [hrest, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    have hLR : S2out.filter (fun p => p.2.natAbs < p.1.natAbs) =
        (S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)) ∪
        (S2out.filter (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; by_cases hp : 0 < p.1; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    have hUD : S2out.filter (fun p => p.1.natAbs < p.2.natAbs) =
        (S2out.filter (fun p => 0 < p.2 ∧ p.1.natAbs < p.2.natAbs)) ∪
        (S2out.filter (fun p => p.2 < 0 ∧ p.1.natAbs < p.2.natAbs)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩; by_cases hp : 0 < p.2; exact Or.inl ⟨h1, hp, h2⟩; exact Or.inr ⟨h1, by omega, h2⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    rw [hLR, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    rw [hUD, Finset.sum_union (by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega)]
    rw [hCL, hCU, hCD]
    omega
  have hCQ : C + Q = UCount g (M - 1) := by
    have hS1_split : UCount g (M - 1) =
        Q + ∑ p ∈ S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)), (g p.1 p.2).toNat := by
      unfold UCount
      exact (Finset.sum_filter_add_sum_filter_not S1 (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs) _).symm
    have hC_eq : C = ∑ p ∈ S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)), (g p.1 p.2).toNat := by
      set R1 := S2out.filter (fun p => 0 < p.1 ∧ p.2.natAbs < p.1.natAbs)
      set R2 := S1.filter (fun p => ¬ (p.1 < 0 ∧ p.2.natAbs < p.1.natAbs))
      change ∑ p ∈ R1, (H p.1 p.2).toNat = ∑ p ∈ R2, (g p.1 p.2).toNat
      rw [← Finset.sum_filter_add_sum_filter_not R1 (fun p => (p.1 - (M : ℤ)).natAbs + p.2.natAbs < M)]
      rw [← Finset.sum_filter_add_sum_filter_not R2 (fun p => p.1.natAbs + p.2.natAbs < M)]
      have hz1 : ∑ p ∈ R1.filter (fun p => ¬ (p.1 - (M : ℤ)).natAbs + p.2.natAbs < M), (H p.1 p.2).toNat = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        simp only [Finset.mem_filter, R1, S2out] at hp
        dsimp only [H]
        rw [Combine_right_cone (M := M) (by omega) hp.1.2.1 hp.1.2.2, hsupp (p.1 - M) p.2 (by omega)]; rfl
      have hz2 : ∑ p ∈ R2.filter (fun p => ¬ p.1.natAbs + p.2.natAbs < M), (g p.1 p.2).toNat = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hsupp p.1 p.2 (by omega)]; rfl
      rw [hz1, hz2, add_zero, add_zero]
      apply Finset.sum_bij (fun p _ => (p.1 - (M : ℤ), p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, R1, R2, S1, S2out, S2] at hp ⊢
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, hp.2⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro q hq
        refine ⟨(q.1 + (M : ℤ), q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, R1, R2, S1, S2out, S2] at hq ⊢
        refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · intro p hp
        simp only [Finset.mem_filter, R1, S2out] at hp
        exact congrArg Bool.toNat (@Combine_right_cone M gi g p.1 p.2 (by omega) hp.1.2.1 hp.1.2.2)
    omega
  rw [hsplit, hsum_in, hsum_out]
  omega


abbrev Sym (f : ℤ → ℤ → Bool) : Prop :=
  (∀ x y : ℤ, f (-x) y = f x y) ∧ (∀ x y : ℤ, f x (-y) = f x y) ∧ (∀ x y : ℤ, f y x = f x y)

def rl (c : Bool) (s : ℕ) : Bool := (654 : ℕ).testBit (c.toNat + 2 * s)

def stp (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool := rl (f x y) (nbrSum f x y)

lemma cell_succ (t : ℕ) (x y : ℤ) : cell 654 (t + 1) x y = stp (cell 654 t) x y := by
  simp only [cell, stp, rl, nbrSum]

lemma rl_false_ne_one (s : ℕ) (h4 : s ≤ 4) (h1 : s ≠ 1) : rl false s = false := by
  interval_cases s <;> first | decide | exact absurd rfl h1

lemma nbrSum_le (f : ℤ → ℤ → Bool) (x y : ℤ) : nbrSum f x y ≤ 4 := by
  unfold nbrSum
  have h1 := Bool.toNat_le (f (x + 1) y)
  have h2 := Bool.toNat_le (f (x - 1) y)
  have h3 := Bool.toNat_le (f x (y + 1))
  have h4 := Bool.toNat_le (f x (y - 1))
  omega

lemma stp_congr' {f g : ℤ → ℤ → Bool} {x y u v : ℤ}
    (h0 : f x y = g u v) (h1 : f (x + 1) y = g (u + 1) v) (h2 : f (x - 1) y = g (u - 1) v)
    (h3 : f x (y + 1) = g u (v + 1)) (h4 : f x (y - 1) = g u (v - 1)) :
    stp f x y = stp g u v := by
  simp only [stp, nbrSum, h0, h1, h2, h3, h4]

lemma stp_false_of {f : ℤ → ℤ → Bool} {x y : ℤ} (h0 : f x y = false)
    (hs : nbrSum f x y ≠ 1) : stp f x y = false := by
  unfold stp
  rw [h0]
  exact rl_false_ne_one _ (nbrSum_le f x y) hs

lemma S_symm (t : ℕ) : Sym (cell 654 t) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> simp only [cell] <;>
      (by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])
  | succ t ih =>
    have hn := nbrSum_symm ih
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [cell_succ, stp]
      rw [ih.1, hn.1]
    · intro x y
      simp only [cell_succ, stp]
      rw [ih.2.1, hn.2.1]
    · intro x y
      simp only [cell_succ, stp]
      rw [ih.2.2, hn.2.2]

lemma S_support (t : ℕ) : ∀ x y : ℤ, t < x.natAbs + y.natAbs → cell 654 t x y = false := by
  induction t with
  | zero =>
    intro x y h
    simp only [cell]
    apply decide_eq_false
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ t ih =>
    intro x y h
    simp only [cell_succ, stp, nbrSum]
    rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    decide

lemma S_diag_false (t : ℕ) :
    ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → cell 654 t x y = false := by
  induction t with
  | zero => intro x y hx _; simp [cell, hx]
  | succ t ih =>
    intro x y hx hxy
    have ⟨_, hsy, hss⟩ := S_symm t
    have h0 : cell 654 t x y = false := ih x y hx hxy
    simp only [cell_succ, stp, nbrSum, h0]
    have hcases : y = x ∨ y = -x := by omega
    rcases hcases with hy | hy
    · rw [hy]
      have h1 : cell 654 t x (x + 1) = cell 654 t (x + 1) x := hss (x + 1) x
      have h2 : cell 654 t x (x - 1) = cell 654 t (x - 1) x := hss (x - 1) x
      rw [h1, h2]
      cases cell 654 t (x + 1) x <;> cases cell 654 t (x - 1) x <;> decide
    · rw [hy]
      have h1 : cell 654 t x (-x + 1) = cell 654 t (x - 1) (-x) := by
        rw [← hsy x (-x + 1), show -(-x + 1) = x - 1 by omega, ← hss x (x - 1), ← hsy (x - 1) x]
      have h2 : cell 654 t x (-x - 1) = cell 654 t (x + 1) (-x) := by
        rw [← hsy x (-x - 1), show -(-x - 1) = x + 1 by omega, ← hss x (x + 1), ← hsy (x + 1) x]
      rw [h1, h2]
      cases cell 654 t (x + 1) (-x) <;> cases cell 654 t (x - 1) (-x) <;> decide

lemma S_origin (t : ℕ) : cell 654 t 0 0 = true := by
  induction t with
  | zero => simp [cell]
  | succ t ih =>
    have ⟨hsx, hsy, hss⟩ := S_symm t
    have h1 : cell 654 t (-1) 0 = cell 654 t 1 0 := hsx 1 0
    have h2 : cell 654 t 0 1 = cell 654 t 1 0 := hss 1 0
    have h3 : cell 654 t 0 (-1) = cell 654 t 1 0 := by rw [hsy 0 1, hss 1 0]
    simp only [cell_succ, stp, nbrSum, zero_add, zero_sub, ih, h1, h2, h3]
    cases cell 654 t 1 0 <;> decide

def tab (N : ℕ) (x y : ℤ) : Bool :=
  decide (x.natAbs ≤ 7 ∧ y.natAbs ≤ 7) && N.testBit ((x + 7).toNat * 15 + (y + 7).toNat)

def NN : ℕ → ℕ
  | 0 => 5192296858534827628530496329220096
  | 1 => 170159356657930428656915835640124276736
  | 2 => 5575356481056575369421307183710856598781952
  | 3 => 182707218541581056421642892502522007897465946112
  | 4 => 5986493413725920017419983007914066558293294077444096
  | 5 => 196180381318326066302422270641240003754743825079516266496
  | 6 => 6427948382859100014866752740262781994071398782882861734166528
  | _ => 210647081303491644290295803427511630903262822574219682102095380608

lemma tab_out (N : ℕ) (x y : ℤ) (h : ¬ (x.natAbs ≤ 7 ∧ y.natAbs ≤ 7)) : tab N x y = false := by
  simp [tab, h]

lemma tab_chk : ∀ t : ℕ, t < 7 → ∀ i : ℕ, i < 17 → ∀ j : ℕ, j < 17 →
    stp (tab (NN t)) ((i : ℤ) - 8) ((j : ℤ) - 8) =
      tab (NN (t + 1)) ((i : ℤ) - 8) ((j : ℤ) - 8) := by
  decide +kernel

lemma tab_zero : ∀ i : ℕ, i < 15 → ∀ j : ℕ, j < 15 →
    cell 654 0 ((i : ℤ) - 7) ((j : ℤ) - 7) = tab (NN 0) ((i : ℤ) - 7) ((j : ℤ) - 7) := by
  decide +kernel

lemma cell_tab : ∀ t, t ≤ 7 → ∀ x y : ℤ, cell 654 t x y = tab (NN t) x y := by
  intro t
  induction t with
  | zero =>
    intro _ x y
    by_cases hb : x.natAbs ≤ 7 ∧ y.natAbs ≤ 7
    · have := tab_zero (x + 7).toNat (by omega) (y + 7).toNat (by omega)
      rwa [show (((x + 7).toNat : ℕ) : ℤ) - 7 = x by omega,
        show (((y + 7).toNat : ℕ) : ℤ) - 7 = y by omega] at this
    · rw [tab_out _ x y hb, S_support 0 x y (by omega)]
  | succ t ih =>
    intro ht x y
    have ih' := ih (by omega)
    rw [cell_succ]
    have hst : stp (cell 654 t) x y = stp (tab (NN t)) x y :=
      stp_congr' (ih' _ _) (ih' _ _) (ih' _ _) (ih' _ _) (ih' _ _)
    rw [hst]
    by_cases hb : x.natAbs ≤ 8 ∧ y.natAbs ≤ 8
    · have := tab_chk t (by omega) (x + 8).toNat (by omega) (y + 8).toNat (by omega)
      rwa [show (((x + 8).toNat : ℕ) : ℤ) - 8 = x by omega,
        show (((y + 8).toNat : ℕ) : ℤ) - 8 = y by omega] at this
    · rw [tab_out (NN (t + 1)) x y (by omega)]
      simp only [stp, nbrSum]
      rw [tab_out (NN t) x y (by omega), tab_out (NN t) (x + 1) y (by omega),
        tab_out (NN t) (x - 1) y (by omega), tab_out (NN t) x (y + 1) (by omega),
        tab_out (NN t) x (y - 1) (by omega)]
      decide

def pv (r k : ℕ) : Bool :=
  if k = 1 then (decide (r = 0) || decide (3 ≤ r))
  else if k = 2 then decide (r < 2)
  else if k = 3 then decide (3 ≤ r)
  else if k = 4 then decide (r < 4)
  else decide (5 ≤ r)

def sel (q : ℕ → Bool) (d b : ℕ) (v : Bool) : Bool :=
  if b = 0 ∧ 1 ≤ d ∧ d ≤ 4 then q d else if b = 1 ∧ d = 4 then q 5 else v

def Pat (T : ℕ) (q : ℕ → Bool) (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  sel q (T - max x.natAbs y.natAbs) (min x.natAbs y.natAbs) (g x y)

def W (q : ℕ → Bool) (d : ℕ) (e : ℤ) : Bool :=
  if d = 0 ∧ e = 0 then true else sel q d e.natAbs (tab (NN 7) (8 - (d : ℤ)) e)

lemma pv_ge5 (r : ℕ) (h : 5 ≤ r) : pv r = pv 5 := by
  funext k
  have h1 : decide (r = 0) = false := decide_eq_false (by omega)
  have h2 : decide (3 ≤ r) = true := decide_eq_true (by omega)
  have h3 : decide (r < 2) = false := decide_eq_false (by omega)
  have h4 : decide (r < 4) = false := decide_eq_false (by omega)
  have h5 : decide (5 ≤ r) = true := decide_eq_true h
  simp only [pv, h1, h2, h3, h4, h5]
  split_ifs <;> rfl

lemma sel_np (q : ℕ → Bool) (d b : ℕ) (v : Bool) (h1 : ¬ (b = 0 ∧ 1 ≤ d ∧ d ≤ 4))
    (h2 : ¬ (b = 1 ∧ d = 4)) : sel q d b v = v := by
  simp only [sel, if_neg h1, if_neg h2]

lemma Pat_np (T : ℕ) (q : ℕ → Bool) (G : ℤ → ℤ → Bool) (x y : ℤ)
    (h1 : ¬ (min x.natAbs y.natAbs = 0 ∧ 1 ≤ T - max x.natAbs y.natAbs ∧
      T - max x.natAbs y.natAbs ≤ 4))
    (h2 : ¬ (min x.natAbs y.natAbs = 1 ∧ T - max x.natAbs y.natAbs = 4)) :
    Pat T q G x y = G x y := by
  unfold Pat
  exact sel_np _ _ _ _ h1 h2

lemma Pat_symm {T : ℕ} {q : ℕ → Bool} {g : ℤ → ℤ → Bool} (hg : Sym g) : Sym (Pat T q g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [Pat, Int.natAbs_neg]
    rw [hg.1]
  · intro x y
    simp only [Pat, Int.natAbs_neg]
    rw [hg.2.1]
  · intro x y
    simp only [Pat]
    rw [hg.2.2, max_comm y.natAbs x.natAbs, min_comm y.natAbs x.natAbs]

lemma window {T : ℕ} (hT : 8 ≤ T) {G R : ℤ → ℤ → Bool} {q : ℕ → Bool}
    (htip : ∀ u y : ℤ, 1 ≤ u → G ((T : ℤ) - 8 + u) y = tab (NN 7) u y)
    (hR0 : R 0 0 = true) (hRd : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → R x y = false)
    (d : ℕ) (e : ℤ) (h1 : e.natAbs ≤ d) (h2 : d + e.natAbs ≤ 8) (h3 : e.natAbs ≤ 3 ∧ d ≤ 7) :
    Combine T (Pat T q G) R ((T : ℤ) - d) e = W q d e := by
  by_cases hde : e.natAbs = d
  · rw [Combine_right_cone (M := T) (x := (T : ℤ) - d) (y := e) (by omega) (by omega) (by omega)]
    by_cases hd0 : d = 0
    · have he : e = 0 := by omega
      rw [show (T : ℤ) - (d : ℤ) - T = 0 by omega, he, hR0]
      unfold W
      rw [if_pos ⟨hd0, rfl⟩]
    · rw [hRd ((T : ℤ) - d - T) e (by omega) (by omega)]
      unfold W
      rw [if_neg (by omega : ¬ (d = 0 ∧ e = 0)), sel_np q d e.natAbs _ (by omega) (by omega),
        ← cell_tab 7 le_rfl, S_support 7 (8 - (d : ℤ)) e (by omega)]
  · simp only [Combine, if_pos (by omega : ((T : ℤ) - d).natAbs + e.natAbs < T)]
    unfold Pat W
    rw [show max ((T : ℤ) - d).natAbs e.natAbs = T - d by omega,
      show min ((T : ℤ) - d).natAbs e.natAbs = e.natAbs by omega,
      show T - (T - d) = d by omega, if_neg (by omega : ¬ (d = 0 ∧ e = 0))]
    have ht := htip (8 - (d : ℤ)) e (by omega)
    rw [show (T : ℤ) - 8 + (8 - (d : ℤ)) = (T : ℤ) - d by ring] at ht
    rw [ht]

abbrev inC2 (d : ℕ) (e : ℤ) : Prop :=
  e.natAbs ≤ 2 ∧ 1 ≤ d ∧ d ≤ 5 ∧ e.natAbs < d

lemma W_dyn_fin : ∀ r : ℕ, r < 6 → ∀ d : ℕ, d < 6 → ∀ i : ℕ, i < 5 →
    (decide (((i : ℤ) - 2).natAbs ≤ 2 ∧ 1 ≤ d ∧ d ≤ 5 ∧ ((i : ℤ) - 2).natAbs < d) &&
    (rl (W (pv r) d ((i : ℤ) - 2)) ((W (pv r) (d - 1) ((i : ℤ) - 2)).toNat +
      (W (pv r) (d + 1) ((i : ℤ) - 2)).toNat + (W (pv r) d ((i : ℤ) - 2 + 1)).toNat +
      (W (pv r) d ((i : ℤ) - 2 - 1)).toNat) != W (pv (min (r + 1) 5)) d ((i : ℤ) - 2))) =
      false := by
  decide +kernel

lemma bne_false (a b : Bool) (h : (a != b) = false) : a = b := by
  revert h
  cases a <;> cases b <;> decide

lemma W_dyn (r d : ℕ) (e : ℤ) (h : inC2 d e) :
    rl (W (pv r) d e) ((W (pv r) (d - 1) e).toNat + (W (pv r) (d + 1) e).toNat +
      (W (pv r) d (e + 1)).toNat + (W (pv r) d (e - 1)).toNat) = W (pv (r + 1)) d e := by
  have h' : e.natAbs ≤ 2 ∧ 1 ≤ d ∧ d ≤ 5 ∧ e.natAbs < d := h
  have hd : d < 6 := by omega
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 5 ∧ e = (i : ℤ) - 2 := ⟨(e + 2).toNat, by omega, by omega⟩
  have hc : decide (((i : ℤ) - 2).natAbs ≤ 2 ∧ 1 ≤ d ∧ d ≤ 5 ∧ ((i : ℤ) - 2).natAbs < d) = true :=
    decide_eq_true h'
  by_cases hr : r < 5
  · have := W_dyn_fin r (by omega) d hd i hi
    rw [hc, Bool.true_and, show min (r + 1) 5 = r + 1 by omega] at this
    exact bne_false _ _ this
  · have := W_dyn_fin 5 (by norm_num) d hd i hi
    rw [hc, Bool.true_and, show min (5 + 1) 5 = 5 by decide] at this
    rw [pv_ge5 r (by omega), pv_ge5 (r + 1) (by omega)]
    exact bne_false _ _ this

set_option maxHeartbeats 1600000 in
lemma local_step {T : ℕ} (hT : 8 ≤ T) {G : ℤ → ℤ → Bool}
    (hsup : ∀ x y : ℤ, T ≤ x.natAbs + y.natAbs → G x y = false)
    (hbdy : ∀ x y : ℤ, x.natAbs + y.natAbs = T - 1 → G x y = true)
    (hfrz : ∀ x y : ℤ, x.natAbs + y.natAbs < T → stp G x y = G x y)
    (htip : ∀ u y : ℤ, 1 ≤ u → G ((T : ℤ) - 8 + u) y = tab (NN 7) u y)
    {r : ℕ} (hr : r < T) {f : ℤ → ℤ → Bool}
    (hf : ∀ x y : ℤ, f x y = Combine T (Pat T (pv r) G) (cell 654 r) x y)
    (x y : ℤ) (hx : 0 < x) (hlt : y.natAbs < x.natAbs) :
    stp f x y = Combine T (Pat T (pv (r + 1)) G) (cell 654 (r + 1)) x y := by
  have hin : ∀ u v : ℤ, u.natAbs + v.natAbs < T → f u v = Pat T (pv r) G u v := by
    intro u v h
    rw [hf]
    simp only [Combine, if_pos h]
  have hout : ∀ u v : ℤ, T ≤ u.natAbs + v.natAbs → 0 < u → v.natAbs ≤ u.natAbs →
      f u v = cell 654 r (u - T) v := by
    intro u v hge' hu hle'
    rw [hf u v]
    rcases lt_or_eq_of_le hle' with hlt' | heq'
    · exact Combine_right_cone hge' hu hlt'
    · simp only [Combine, if_neg (by omega : ¬ (u.natAbs + v.natAbs < T)), if_pos heq'.symm]
      by_cases hsmall : 2 * u.natAbs = T
      · exact (S_diag_false r (u - T) v (by omega) (by omega)).symm
      · exact (S_support r (u - T) v (by omega)).symm
  have hwin : ∀ (d : ℕ) (e : ℤ), e.natAbs ≤ d → d + e.natAbs ≤ 8 → e.natAbs ≤ 3 ∧ d ≤ 7 →
      f ((T : ℤ) - d) e = W (pv r) d e := by
    intro d e h1 h2 h3
    rw [hf]
    exact window hT htip (S_origin r) (S_diag_false r) d e h1 h2 h3
  by_cases hinn : x.natAbs + y.natAbs < T
  · simp only [Combine, if_pos hinn]
    by_cases hc2' : y.natAbs ≤ 2 ∧ T ≤ x.toNat + 5
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, x = (T : ℤ) - d := ⟨T - x.toNat, by omega⟩
      have hc2 : inC2 d y := ⟨by omega, by omega, by omega, by omega⟩
      subst hd
      have e0 := hwin d y (by omega) (by omega) (by omega)
      have e1 := hwin (d - 1) y (by omega) (by omega) (by omega)
      have e2 := hwin (d + 1) y (by omega) (by omega) (by omega)
      have e3 := hwin d (y + 1) (by omega) (by omega) (by omega)
      have e4 := hwin d (y - 1) (by omega) (by omega) (by omega)
      rw [show ((T : ℤ) - ((d - 1 : ℕ) : ℤ)) = (T : ℤ) - d + 1 by omega] at e1
      rw [show ((T : ℤ) - ((d + 1 : ℕ) : ℤ)) = (T : ℤ) - d - 1 by omega] at e2
      have hs : stp f ((T : ℤ) - d) y = rl (W (pv r) d y) ((W (pv r) (d - 1) y).toNat +
          (W (pv r) (d + 1) y).toNat + (W (pv r) d (y + 1)).toNat +
          (W (pv r) d (y - 1)).toNat) := by
        simp only [stp, nbrSum, e0, e1, e2, e3, e4]
      rw [hs, W_dyn r d y hc2]
      have hw := window hT htip (S_origin (r + 1)) (S_diag_false (r + 1)) (q := pv (r + 1)) d y
        (by omega) (by omega) (by omega)
      simp only [Combine, if_pos hinn] at hw
      exact hw.symm
    · have key : ∀ u v : ℤ, ((u = x ∧ v = y) ∨ (u = x + 1 ∧ v = y) ∨ (u = x - 1 ∧ v = y) ∨
          (u = x ∧ v = y + 1) ∨ (u = x ∧ v = y - 1)) → f u v = G u v := by
        intro u v huv
        have hc3 : 3 ≤ y.natAbs ∨ x + 6 ≤ (T : ℤ) := by omega
        by_cases hi : u.natAbs + v.natAbs < T
        · rw [hin u v hi]
          exact Pat_np T _ G u v (by omega) (by omega)
        · rw [hsup u v (by omega), hout u v (by omega) (by omega) (by omega)]
          exact S_diag_false r (u - T) v (by omega) (by omega)
      have hs : stp f x y = stp G x y :=
        stp_congr' (key x y (by omega)) (key (x + 1) y (by omega)) (key (x - 1) y (by omega))
          (key x (y + 1) (by omega)) (key x (y - 1) (by omega))
      rw [hs, hfrz x y hinn]
      exact (Pat_np T _ G x y (by omega) (by omega)).symm
  · have hge : T ≤ x.natAbs + y.natAbs := by omega
    rw [Combine_right_cone hge hx hlt]
    by_cases hbd : x.natAbs + y.natAbs = T
    · by_cases hy : y = 0
      · subst hy
        have hxT : x = T := by omega
        subst hxT
        rw [sub_self, S_origin (r + 1)]
        have e0 : f (T : ℤ) 0 = true := by
          rw [hout (T : ℤ) 0 (by omega) (by omega) (by omega), sub_self]
          exact S_origin r
        have e1 : f ((T : ℤ) + 1) 0 = cell 654 r 1 0 := by
          rw [hout ((T : ℤ) + 1) 0 (by omega) (by omega) (by omega),
            show (T : ℤ) + 1 - T = 1 by ring]
        have e3 : f (T : ℤ) 1 = cell 654 r 1 0 := by
          rw [hout (T : ℤ) 1 (by omega) (by omega) (by omega), sub_self]
          exact (S_symm r).2.2 1 0
        have e4 : f (T : ℤ) (-1) = cell 654 r 1 0 := by
          rw [hout (T : ℤ) (-1) (by omega) (by omega) (by omega), sub_self, (S_symm r).2.1 0 1]
          exact (S_symm r).2.2 1 0
        simp only [stp, nbrSum, zero_add, zero_sub, e0, e1, e3, e4]
        cases cell 654 r 1 0 <;> cases f ((T : ℤ) - 1) 0 <;> decide
      · have hxd : x - (T : ℤ) ≠ 0 := by omega
        rw [S_diag_false (r + 1) (x - T) y hxd (by omega)]
        have h0 : f x y = false := by
          rw [hout x y hge hx (by omega)]
          exact S_diag_false r (x - T) y hxd (by omega)
        apply stp_false_of h0
        have hL : f (x - 1) y = true := by
          rw [hin (x - 1) y (by omega), Pat_np T _ G (x - 1) y (by omega) (by omega)]
          exact hbdy (x - 1) y (by omega)
        unfold nbrSum
        rw [hL]
        by_cases hsp : x = (T : ℤ) - 1
        · have hy1 : y = 1 ∨ y = -1 := by omega
          have hP : f x 0 = pv r 1 := by
            rw [hin x 0 (by omega)]
            unfold Pat
            rw [show T - max x.natAbs (0 : ℤ).natAbs = 1 by omega,
              show min x.natAbs (0 : ℤ).natAbs = 0 by omega]
            rfl
          have hA : f (x + 1) y = cell 654 r 0 y := by
            rw [hout (x + 1) y (by omega) (by omega) (by omega),
              show x + 1 - (T : ℤ) = 0 by omega]
          by_cases hr12 : r = 1 ∨ r = 2
          · have hB : cell 654 r 0 y = true := by
              rcases hr12 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> decide +kernel
            rw [hA, hB]
            simp only [Bool.toNat_true]
            omega
          · have hQ : pv r 1 = true := by
              unfold pv
              rw [if_pos rfl]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              omega
            rcases hy1 with rfl | rfl
            · rw [show ((1 : ℤ) - 1) = 0 by norm_num, hP, hQ]
              simp only [Bool.toNat_true]
              omega
            · rw [show ((-1 : ℤ) + 1) = 0 by norm_num, hP, hQ]
              simp only [Bool.toNat_true]
              omega
        · by_cases hypos : 0 < y
          · have hD : f x (y - 1) = true := by
              rw [hin x (y - 1) (by omega), Pat_np T _ G x (y - 1) (by omega) (by omega)]
              exact hbdy x (y - 1) (by omega)
            rw [hD]
            simp only [Bool.toNat_true]
            omega
          · have hU : f x (y + 1) = true := by
              rw [hin x (y + 1) (by omega), Pat_np T _ G x (y + 1) (by omega) (by omega)]
              exact hbdy x (y + 1) (by omega)
            rw [hU]
            simp only [Bool.toNat_true]
            omega
    · have hgt : T < x.natAbs + y.natAbs := by omega
      rw [cell_succ]
      have heq0 : f x y = cell 654 r (x - T) y := hout x y hge hx (by omega)
      have heq1 : f (x + 1) y = cell 654 r (x - T + 1) y := by
        rw [show x - (T : ℤ) + 1 = (x + 1) - T by ring]
        exact hout (x + 1) y (by omega) (by omega) (by omega)
      have heq2 : f (x - 1) y = cell 654 r (x - T - 1) y := by
        rw [show x - (T : ℤ) - 1 = (x - 1) - T by ring]
        exact hout (x - 1) y (by omega) (by omega) (by omega)
      have heq3 : f x (y + 1) = cell 654 r (x - T) (y + 1) :=
        hout x (y + 1) (by omega) hx (by omega)
      have heq4 : f x (y - 1) = cell 654 r (x - T) (y - 1) :=
        hout x (y - 1) (by omega) hx (by omega)
      exact stp_congr' heq0 heq1 heq2 heq3 heq4

lemma W0 : ∀ d : ℕ, d < 5 → ∀ i : ℕ, i < 3 → 1 ≤ d →
    W (pv 0) d ((i : ℤ) - 1) = tab (NN 7) (8 - (d : ℤ)) ((i : ℤ) - 1) := by
  decide +kernel

lemma Pat0 {T : ℕ} (hT : 8 ≤ T) {G : ℤ → ℤ → Bool} (hG : Sym G)
    (htip : ∀ u y : ℤ, 1 ≤ u → G ((T : ℤ) - 8 + u) y = tab (NN 7) u y) :
    ∀ x y : ℤ, Pat T (pv 0) G x y = G x y := by
  apply symm_reduce (Pat_symm hG) hG
  · intro x y hx hlt
    by_cases hp : y.natAbs ≤ 1 ∧ T ≤ x.toNat + 4 ∧ x.natAbs + y.natAbs < T
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, x = (T : ℤ) - d := ⟨T - x.toNat, by omega⟩
      subst hd
      have hw := window hT htip (S_origin 0) (S_diag_false 0) (q := pv 0) d y
        (by omega) (by omega) (by omega)
      simp only [Combine, if_pos hp.2.2] at hw
      rw [hw]
      have ht := htip (8 - (d : ℤ)) y (by omega)
      rw [show (T : ℤ) - 8 + (8 - (d : ℤ)) = (T : ℤ) - d by ring] at ht
      rw [ht]
      have := W0 d (by omega) (y + 1).toNat (by omega) (by omega)
      rwa [show (((y + 1).toNat : ℕ) : ℤ) - 1 = y by omega] at this
    · exact Pat_np T _ G x y (by omega) (by omega)
  · intro x y hxy
    exact Pat_np T _ G x y (by omega) (by omega)

lemma doubling {T : ℕ} (hT : 8 ≤ T)
    (hbdy : ∀ x y : ℤ, x.natAbs + y.natAbs = T - 1 → cell 654 (T - 1) x y = true)
    (hfrzT : ∀ x y : ℤ, x.natAbs + y.natAbs < T → cell 654 T x y = cell 654 (T - 1) x y)
    (htip : ∀ u y : ℤ, 1 ≤ u → cell 654 (T - 1) ((T : ℤ) - 8 + u) y = tab (NN 7) u y) :
    ∀ r : ℕ, r ≤ T → ∀ x y : ℤ,
      cell 654 (T + r) x y =
        Combine T (Pat T (pv r) (cell 654 (T - 1))) (cell 654 r) x y := by
  have hG := S_symm (T - 1)
  have hsup : ∀ x y : ℤ, T ≤ x.natAbs + y.natAbs → cell 654 (T - 1) x y = false :=
    fun x y h => S_support (T - 1) x y (by omega)
  have hstepG : ∀ x y : ℤ, stp (cell 654 (T - 1)) x y = cell 654 T x y := by
    intro x y
    rw [← cell_succ, show T - 1 + 1 = T by omega]
  have hfrz : ∀ x y : ℤ, x.natAbs + y.natAbs < T →
      stp (cell 654 (T - 1)) x y = cell 654 (T - 1) x y := by
    intro x y h
    rw [hstepG, hfrzT x y h]
  have hdiagc : ∀ (q : ℕ → Bool) (R : ℤ → ℤ → Bool) (t : ℕ) (x y : ℤ),
      x.natAbs = y.natAbs →
      cell 654 t x y = Combine T (Pat T q (cell 654 (T - 1))) R x y := by
    intro q R t x y hxy
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y = 0 := by omega
      subst hy0
      rw [S_origin]
      simp only [Combine, Int.natAbs_zero, add_zero, if_pos (by omega : 0 < T)]
      rw [Pat_np T q _ 0 0 (by omega) (by omega)]
      exact (S_origin (T - 1)).symm
    · rw [S_diag_false t x y hx0 hxy]
      by_cases hin : x.natAbs + y.natAbs < T
      · simp only [Combine, if_pos hin]
        rw [Pat_np T q _ x y (by omega) (by omega)]
        exact (S_diag_false (T - 1) x y hx0 hxy).symm
      · simp only [Combine, if_neg hin, if_pos hxy]
  intro r
  induction r with
  | zero =>
    intro _
    apply symm_reduce (S_symm (T + 0))
      (Combine_symm (M := T) (Pat_symm (T := T) (q := pv 0) hG) (S_symm 0))
    · intro x y hx hlt
      rw [add_zero]
      by_cases hin : x.natAbs + y.natAbs < T
      · simp only [Combine, if_pos hin]
        rw [Pat0 hT hG htip x y]
        exact hfrzT x y hin
      · have hge : T ≤ x.natAbs + y.natAbs := by omega
        rw [Combine_right_cone hge hx hlt, ← hstepG]
        by_cases hbd : x.natAbs + y.natAbs = T
        · by_cases hy : y = 0
          · subst hy
            have hxT : x = T := by omega
            subst hxT
            rw [sub_self, S_origin 0]
            simp only [stp, nbrSum]
            rw [hsup (T : ℤ) 0 (by omega), hsup ((T : ℤ) + 1) 0 (by omega),
              hbdy ((T : ℤ) - 1) 0 (by omega), hsup (T : ℤ) (0 + 1) (by omega),
              hsup (T : ℤ) (0 - 1) (by omega)]
            decide
          · rw [S_diag_false 0 (x - T) y (by omega) (by omega)]
            apply stp_false_of (hsup x y (by omega))
            have hL : cell 654 (T - 1) (x - 1) y = true := hbdy (x - 1) y (by omega)
            unfold nbrSum
            by_cases hypos : 0 < y
            · have hD : cell 654 (T - 1) x (y - 1) = true := hbdy x (y - 1) (by omega)
              rw [hL, hD]
              simp only [Bool.toNat_true]
              omega
            · have hU : cell 654 (T - 1) x (y + 1) = true := hbdy x (y + 1) (by omega)
              rw [hL, hU]
              simp only [Bool.toNat_true]
              omega
        · rw [hstepG, S_support T x y (by omega), S_support 0 (x - T) y (by omega)]
    · intro x y hxy
      exact hdiagc _ _ _ x y hxy
  | succ r ihr =>
    intro hrM
    have hcur := ihr (by omega)
    apply symm_reduce (S_symm (T + (r + 1)))
      (Combine_symm (M := T) (Pat_symm (T := T) (q := pv (r + 1)) hG) (S_symm (r + 1)))
    · intro x y hx hlt
      rw [show T + (r + 1) = (T + r) + 1 by omega, cell_succ]
      exact local_step hT hsup hbdy hfrz htip (by omega) hcur x y hx hlt
    · intro x y hxy
      exact hdiagc _ _ _ x y hxy

lemma base_bdy : ∀ i : ℕ, i < 15 → ∀ j : ℕ, j < 15 → ((i : ℤ) - 7).natAbs + ((j : ℤ) - 7).natAbs = 7 →
    tab (NN 7) ((i : ℤ) - 7) ((j : ℤ) - 7) = true := by
  decide +kernel

lemma base_frz : ∀ i : ℕ, i < 15 → ∀ j : ℕ, j < 15 → ((i : ℤ) - 7).natAbs + ((j : ℤ) - 7).natAbs < 8 →
    stp (tab (NN 7)) ((i : ℤ) - 7) ((j : ℤ) - 7) = tab (NN 7) ((i : ℤ) - 7) ((j : ℤ) - 7) := by
  decide +kernel

lemma master (m : ℕ) (hm : 3 ≤ m) :
    (∀ x y : ℤ, x.natAbs + y.natAbs = 2 ^ m - 1 → cell 654 (2 ^ m - 1) x y = true) ∧
    (∀ x y : ℤ, x.natAbs + y.natAbs < 2 ^ m →
      cell 654 (2 ^ m) x y = cell 654 (2 ^ m - 1) x y) ∧
    (∀ u y : ℤ, 1 ≤ u →
      cell 654 (2 ^ m - 1) (((2 ^ m : ℕ) : ℤ) - 8 + u) y = tab (NN 7) u y) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h7 : ∀ x y : ℤ, cell 654 7 x y = tab (NN 7) x y := cell_tab 7 le_rfl
    have e8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [e8]
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      rw [show 8 - 1 = 7 by norm_num] at h ⊢
      rw [h7]
      have := base_bdy (x + 7).toNat (by omega) (y + 7).toNat (by omega)
      rw [show (((x + 7).toNat : ℕ) : ℤ) - 7 = x by omega,
        show (((y + 7).toNat : ℕ) : ℤ) - 7 = y by omega] at this
      exact this h
    · intro x y h
      rw [show 8 - 1 = 7 by norm_num, show 8 = 7 + 1 by norm_num, cell_succ]
      have hst : stp (cell 654 7) x y = stp (tab (NN 7)) x y :=
        stp_congr' (h7 _ _) (h7 _ _) (h7 _ _) (h7 _ _) (h7 _ _)
      rw [hst, h7]
      have := base_frz (x + 7).toNat (by omega) (y + 7).toNat (by omega)
      rw [show (((x + 7).toNat : ℕ) : ℤ) - 7 = x by omega,
        show (((y + 7).toNat : ℕ) : ℤ) - 7 = y by omega] at this
      exact this (by omega)
    · intro u y hu
      rw [show 8 - 1 = 7 by norm_num, show ((8 : ℕ) : ℤ) - 8 + u = u by norm_num]
      exact h7 u y
  | succ m hm ih =>
    obtain ⟨ih_bdy, ih_frz, ih_tip⟩ := ih
    have h2T : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hT : 8 ≤ 2 ^ m := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
      norm_num at this
      exact this
    rw [h2T]
    generalize 2 ^ m = T at ih_bdy ih_frz ih_tip hT ⊢
    have dbl := doubling hT ih_bdy ih_frz ih_tip
    have htop : ∀ x y : ℤ, cell 654 (2 * T - 1) x y =
        Combine T (Pat T (pv 5) (cell 654 (T - 1))) (cell 654 (T - 1)) x y := by
      intro x y
      have := dbl (T - 1) (by omega) x y
      rwa [show T + (T - 1) = 2 * T - 1 by omega, pv_ge5 (T - 1) (by omega)] at this
    have htop2 : ∀ x y : ℤ, cell 654 (2 * T) x y =
        Combine T (Pat T (pv 5) (cell 654 (T - 1))) (cell 654 T) x y := by
      intro x y
      have := dbl T le_rfl x y
      rwa [show T + T = 2 * T by omega, pv_ge5 T (by omega)] at this
    refine ⟨?_, ?_, ?_⟩
    · intro x y hsum
      rw [htop x y]
      simp only [Combine, if_neg (by omega : ¬ (x.natAbs + y.natAbs < T)),
        if_neg (by omega : ¬ (x.natAbs = y.natAbs))]
      split_ifs with hylt hx hy
      · exact ih_bdy (x - T) y (by omega)
      · exact ih_bdy (x + T) y (by omega)
      · exact ih_bdy x (y - T) (by omega)
      · exact ih_bdy x (y + T) (by omega)
    · intro x y hlt
      rw [htop x y, htop2 x y]
      simp only [Combine]
      split_ifs
      · rfl
      · rfl
      · exact ih_frz (x - T) y (by omega)
      · exact ih_frz (x + T) y (by omega)
      · exact ih_frz x (y - T) (by omega)
      · exact ih_frz x (y + T) (by omega)
    · intro u y hu
      by_cases hc : y.natAbs < (((2 * T : ℕ) : ℤ) - 8 + u).natAbs
      · rw [htop, Combine_right_cone (by omega) (by omega) hc,
          show ((2 * T : ℕ) : ℤ) - 8 + u - T = (T : ℤ) - 8 + u by push_cast; ring]
        exact ih_tip u y hu
      · rw [S_support (2 * T - 1) _ _ (by omega), ← cell_tab 7 le_rfl,
          S_support 7 u y (by omega)]

lemma ind_sum (F : Finset (ℤ × ℤ)) (a b : ℤ) (hc : (a, b) ∈ F) :
    ∑ p ∈ F, (if p.1 = a ∧ p.2 = b then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro p _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext h1 h2)
  · intro h
    exact absurd hc h

lemma sel_diff (d b : ℕ) (v : Bool) :
    (sel (pv 5) d b v).toNat +
      ((if b = 0 ∧ d = 2 then 1 else 0) + (if b = 0 ∧ d = 4 then 1 else 0)) =
    (sel (pv 0) d b v).toNat +
      ((if b = 0 ∧ d = 3 then 1 else 0) + (if b = 1 ∧ d = 4 then 1 else 0)) := by
  by_cases h1 : b = 0 ∧ 1 ≤ d ∧ d ≤ 4
  · obtain ⟨rfl, hd1, hd4⟩ := h1
    interval_cases d <;> cases v <;> decide
  · by_cases h2 : b = 1 ∧ d = 4
    · obtain ⟨rfl, rfl⟩ := h2
      cases v <;> decide
    · rw [sel_np _ d b v h1 h2, sel_np _ d b v h1 h2]
      split_ifs <;> omega

def LC (T : ℕ) : Finset (ℤ × ℤ) :=
  ((@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-((T - 1 : ℕ) : ℤ)) ((T - 1 : ℕ) : ℤ)) ×ˢ
    (@Finset.Icc ℤ _ Int.instLocallyFiniteOrder (-((T - 1 : ℕ) : ℤ)) ((T - 1 : ℕ) : ℤ))).filter
    (fun p => p.1 < 0 ∧ p.2.natAbs < p.1.natAbs)

lemma mem_LC (T : ℕ) (a b : ℤ) :
    (a, b) ∈ LC T ↔ ((-((T - 1 : ℕ) : ℤ) ≤ a ∧ a ≤ ((T - 1 : ℕ) : ℤ)) ∧
      (-((T - 1 : ℕ) : ℤ) ≤ b ∧ b ≤ ((T - 1 : ℕ) : ℤ))) ∧ (a < 0 ∧ b.natAbs < a.natAbs) := by
  simp only [LC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

lemma UCount_Pat {T : ℕ} (hT : 8 ≤ T) {G : ℤ → ℤ → Bool} (hG : Sym G) (hG0 : G 0 0 = true)
    (hGd : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → G x y = false)
    (htip : ∀ u y : ℤ, 1 ≤ u → G ((T : ℤ) - 8 + u) y = tab (NN 7) u y) :
    UCount (Pat T (pv 5) G) (T - 1) = UCount G (T - 1) + 4 := by
  have hP0 : Pat T (pv 5) G 0 0 = true := by
    rw [Pat_np T _ G 0 0 (by omega) (by omega)]
    exact hG0
  have hPd : ∀ x y : ℤ, x ≠ 0 → x.natAbs = y.natAbs → Pat T (pv 5) G x y = false := by
    intro x y hx hxy
    rw [Pat_np T _ G x y (by omega) (by omega)]
    exact hGd x y hx hxy
  have e1 : UCount (Pat T (pv 5) G) (T - 1) =
      1 + 4 * ∑ p ∈ LC T, (Pat T (pv 5) G p.1 p.2).toNat :=
    UCount_quadrant_decomp (M := T) (by omega) (Pat_symm (T := T) (q := pv 5) hG) hP0 hPd
  have e2 : UCount G (T - 1) = 1 + 4 * ∑ p ∈ LC T, (G p.1 p.2).toNat :=
    UCount_quadrant_decomp (M := T) (by omega) hG hG0 hGd
  have hpt : ∀ p ∈ LC T, (Pat T (pv 5) G p.1 p.2).toNat +
      ((if p.1 = -((T : ℤ) - 2) ∧ p.2 = 0 then 1 else 0) +
        (if p.1 = -((T : ℤ) - 4) ∧ p.2 = 0 then 1 else 0)) =
      (G p.1 p.2).toNat + ((if p.1 = -((T : ℤ) - 3) ∧ p.2 = 0 then 1 else 0) +
        ((if p.1 = -((T : ℤ) - 4) ∧ p.2 = 1 then 1 else 0) +
          (if p.1 = -((T : ℤ) - 4) ∧ p.2 = -1 then 1 else 0))) := by
    intro p hp
    obtain ⟨x, y⟩ := p
    rw [mem_LC] at hp
    have key := sel_diff (T - max x.natAbs y.natAbs) (min x.natAbs y.natAbs) (G x y)
    have i1 : (if min x.natAbs y.natAbs = 0 ∧ T - max x.natAbs y.natAbs = 2 then 1 else 0) =
        (if x = -((T : ℤ) - 2) ∧ y = 0 then 1 else 0) := if_congr (by omega) rfl rfl
    have i2 : (if min x.natAbs y.natAbs = 0 ∧ T - max x.natAbs y.natAbs = 4 then 1 else 0) =
        (if x = -((T : ℤ) - 4) ∧ y = 0 then 1 else 0) := if_congr (by omega) rfl rfl
    have i3 : (if min x.natAbs y.natAbs = 0 ∧ T - max x.natAbs y.natAbs = 3 then 1 else 0) =
        (if x = -((T : ℤ) - 3) ∧ y = 0 then 1 else 0) := if_congr (by omega) rfl rfl
    have i4 : (if min x.natAbs y.natAbs = 1 ∧ T - max x.natAbs y.natAbs = 4 then 1 else 0) =
        (if x = -((T : ℤ) - 4) ∧ y = 1 then 1 else 0) +
          (if x = -((T : ℤ) - 4) ∧ y = -1 then 1 else 0) := by
      split_ifs <;> omega
    rw [i1, i2, i3, i4] at key
    have hp0 : Pat T (pv 0) G x y = G x y := Pat0 hT hG htip x y
    show (Pat T (pv 5) G x y).toNat + _ = (G x y).toNat + _
    rw [← hp0]
    exact key
  have hs := Finset.sum_congr (rfl : LC T = LC T) hpt
  simp only [Finset.sum_add_distrib] at hs
  rw [ind_sum (LC T) (-((T : ℤ) - 2)) 0 (by rw [mem_LC]; omega),
    ind_sum (LC T) (-((T : ℤ) - 4)) 0 (by rw [mem_LC]; omega),
    ind_sum (LC T) (-((T : ℤ) - 3)) 0 (by rw [mem_LC]; omega),
    ind_sum (LC T) (-((T : ℤ) - 4)) 1 (by rw [mem_LC]; omega),
    ind_sum (LC T) (-((T : ℤ) - 4)) (-1) (by rw [mem_LC]; omega)] at hs
  omega

lemma cnt_step {T : ℕ} (hT : 8 ≤ T)
    (hbdy : ∀ x y : ℤ, x.natAbs + y.natAbs = T - 1 → cell 654 (T - 1) x y = true)
    (hfrzT : ∀ x y : ℤ, x.natAbs + y.natAbs < T → cell 654 T x y = cell 654 (T - 1) x y)
    (htip : ∀ u y : ℤ, 1 ≤ u → cell 654 (T - 1) ((T : ℤ) - 8 + u) y = tab (NN 7) u y) :
    UCount (cell 654 (2 * T - 1)) (2 * T - 1) = 4 * UCount (cell 654 (T - 1)) (T - 1) + 5 := by
  have dbl := doubling hT hbdy hfrzT htip
  have hfn : cell 654 (2 * T - 1) =
      Combine T (Pat T (pv 5) (cell 654 (T - 1))) (cell 654 (T - 1)) := by
    funext x y
    have := dbl (T - 1) (by omega) x y
    rwa [show T + (T - 1) = 2 * T - 1 by omega, pv_ge5 (T - 1) (by omega)] at this
  have hisup : ∀ x y : ℤ, T ≤ x.natAbs + y.natAbs →
      Pat T (pv 5) (cell 654 (T - 1)) x y = false := by
    intro x y h
    rw [Pat_np T _ _ x y (by omega) (by omega)]
    exact S_support (T - 1) x y (by omega)
  rw [hfn, UCount_Combine (M := T) (g := cell 654 (T - 1))
    (gi := Pat T (pv 5) (cell 654 (T - 1))) (by omega)
    (fun x y h => S_support (T - 1) x y (by omega)) hisup
    (S_symm (T - 1)) (Pat_symm (S_symm (T - 1))) (S_origin (T - 1)) (S_diag_false (T - 1)),
    UCount_Pat hT (G := cell 654 (T - 1)) (S_symm (T - 1)) (S_origin (T - 1)) (S_diag_false (T - 1)) htip]
  omega

lemma onCount_eq (t : ℕ) : onCount 654 t = UCount (cell 654 t) t := by
  unfold onCount UCount
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => ((p.1 : ℤ) - (t : ℤ), (p.2 : ℤ) - (t : ℤ)))
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_Icc] at hq
    refine ⟨((q.1 + (t : ℤ)).toNat, (q.2 + (t : ℤ)).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext <;> simp <;> omega
  · intro p _
    cases cell 654 t ((p.1 : ℤ) - (t : ℤ)) ((p.2 : ℤ) - (t : ℤ)) <;> rfl

lemma count7 : onCount 654 7 = 69 := by
  unfold onCount
  simp only [cell_tab 7 le_rfl]
  decide +kernel

lemma cnt (m : ℕ) (hm : 3 ≤ m) :
    3 * UCount (cell 654 (2 ^ m - 1)) (2 ^ m - 1) + 5 = 53 * 4 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e : UCount (cell 654 7) 7 = 69 := by rw [← onCount_eq, count7]
    have e7 : 2 ^ 3 - 1 = 7 := by norm_num
    rw [e7, e]
    norm_num
  | succ m hm ih =>
    obtain ⟨b, f, t⟩ := master m hm
    have h2T : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hT : 8 ≤ 2 ^ m := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
      norm_num at this
      exact this
    have hp : 4 ^ (m + 1 - 2) = 4 * 4 ^ (m - 2) := by
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
      ring
    rw [h2T, hp]
    generalize 2 ^ m = T at b f t hT ih ⊢
    rw [cnt_step hT b f t]
    omega

end OMA.OeisA273331

theorem OMA.solution : type_of% @OMA.S_oeis_a273331.main := by
  intro n hn
  have h := OMA.OeisA273331.cnt n hn
  unfold OMA.S_oeis_a273331.a
  rw [OMA.OeisA273331.onCount_eq]
  generalize OMA.OeisA273331.UCount (OMA.S_oeis_a273331.cell 654 (2 ^ n - 1)) (2 ^ n - 1) = c
    at h ⊢
  have hq : (3 * (c : ℚ) + 5) = 53 * (4 : ℚ) ^ (n - 2) := by exact_mod_cast h
  rw [eq_div_iff (by norm_num : (3 : ℚ) ≠ 0)]
  push_cast
  linarith
