import OMAStatements.S_oeis_a257594

/-!
The three axial widths in `x`, `y`, and `x + y` sum to at most the length of a closed chain.
The embedding hexagon of these widths, as in the triangular-grid isoperimetric problem,
contains every enclosed lattice point strictly inside its six supporting lines. Counting
those points reduces to subtracting two triangular corners from a q12. Six explicit
choices of widths and cuts attain the bound, and the same count is the number of partitions
into at most three parts by a recurrence of step six.
-/

open OMA.S_oeis_a257594

namespace OMA.A257594Proof

open Finset
open scoped BigOperators

noncomputable section

lemma q59 (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    congr 1
    simp [Fin.ext_iff]

/-- Any displacement along a cycle costs at least twice its size in total variation. -/
lemma q65 (n : ℕ) (f : Fin n → ℤ) (i j : Fin n) :
    2 * (f j - f i) ≤ ∑ t : Fin n, |f (finRotate n t) - f t| := by
  let g (t : Fin n) := f (finRotate n t) - f t
  have hsum : ∑ t : Fin n, g t = 0 := by
    simp only [g, sum_sub_distrib, Equiv.sum_comp (finRotate n) f, sub_self]
  let F (t : ℕ) : ℤ := if h : t < n then f ⟨t, h⟩ else 0
  let W := ∑ t : Fin n, |g t|
  have arc (u v : Fin n) (huv : u.val ≤ v.val) (e : ℤ) (he : e = 1 ∨ e = -1) :
      2 * (e * (f v - f u)) ≤ W := by
    have H (t : ℕ) (ht : t ∈ Ico u.val v.val) : t < n := by
      have := (mem_Ico.mp ht).2
      omega
    let emb : ↥(Ico u.val v.val) → Fin n := fun t => ⟨t.1, H _ t.2⟩
    have hemb : Function.Injective emb := by
      intro x y h
      exact Subtype.ext (congrArg Fin.val h)
    let T := (Ico u.val v.val).attach.map ⟨emb, hemb⟩
    have hT : (∑ t ∈ T, g t) = f v - f u := by
      calc
        (∑ t ∈ T, g t) = ∑ t ∈ (Ico u.val v.val).attach, (F (t.val+1) - F t.val) := by
          rw [sum_map]
          apply sum_congr rfl
          intro t _
          have hs : t.val + 1 < n := by have := (mem_Ico.mp t.2).2; omega
          have ht := H t.val t.2
          simp only [emb, g, Function.Embedding.coeFn_mk, F, dif_pos ht, dif_pos hs]
          congr 2
          apply Fin.ext
          rw [q59]
          change (if t.val + 1 = n then 0 else t.val + 1) = t.val + 1
          rw [if_neg (by omega)]
        _ = F v.val - F u.val := by
          rw [sum_attach _ (fun t : ℕ => F (t+1) - F t), sum_Ico_eq_sub _ huv,
            sum_range_sub, sum_range_sub]
          ring
        _ = f v - f u := by simp [F, u.isLt, v.isLt]
    calc
      2 * (e * (f v - f u)) = ∑ t ∈ T, 2 * (e * g t) := by
        rw [← hT, mul_sum, mul_sum]
      _ ≤ ∑ t ∈ T, (|g t| + e * g t) := by
        apply sum_le_sum
        intro t _
        rcases he with rfl | rfl
        · linarith [le_abs_self (g t)]
        · linarith [neg_le_abs (g t)]
      _ ≤ ∑ t : Fin n, (|g t| + e * g t) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
        intro t _ _
        rcases he with rfl | rfl
        · linarith [neg_le_abs (g t)]
        · linarith [le_abs_self (g t)]
      _ = W := by rw [sum_add_distrib, ← mul_sum, hsum, mul_zero, add_zero]
  rcases le_total i.val j.val with h | h
  · simpa [g, W] using arc i j h 1 (Or.inl rfl)
  · simpa [g, W, neg_sub] using arc j i h (-1) (Or.inr rfl)

def q1 (d : Fin 3) (p : ℤ × ℤ) : ℤ :=
  ![p.1, p.2, p.1 + p.2] d

lemma q57 (p q : ℤ × ℤ) (h : Touch p q) :
    ∑ d : Fin 3, |q1 d q - q1 d p| = 2 := by
  simp only [Touch, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [Prod.mk_sub_mk, Prod.mk.injEq] at h
  rw [Fin.sum_univ_three]
  change |qx - px| + |qy - py| + |qx + qy - (px + py)| = 2
  rcases h with h | h | h | h | h | h <;>
    obtain ⟨hx, hy⟩ := h <;> rw [hx, hy, show qx + qy - (px + py) =
      (qx - px) + (qy - py) by ring, hx, hy] <;> decide

noncomputable def q19 : (ℝ × ℝ) →L[ℝ] ℝ :=
  (Real.sqrt 3 / 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ

noncomputable def q33 : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - (1 / 2 : ℝ) • q19

noncomputable def q51 (d : Fin 3) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ![q33, q19, q33 + q19] d

lemma q29 (p : ℤ × ℤ) : q19 (center p) = (p.2 : ℝ) := by
  have hr : Real.sqrt 3 / 2 ≠ 0 := by positivity
  change (Real.sqrt 3 / 2)⁻¹ * ((p.2 : ℝ) * (Real.sqrt 3 / 2)) = (p.2 : ℝ)
  field_simp [hr]

lemma q45 (p : ℤ × ℤ) : q33 (center p) = (p.1 : ℝ) := by
  change (center p).1 - (1 / 2 : ℝ) * q19 (center p) = (p.1 : ℝ)
  rw [q29]
  simp [center]
  ring

@[simp] lemma q72 (d : Fin 3) (p : ℤ × ℤ) :
    q51 d (center p) = (q1 d p : ℝ) := by
  fin_cases d <;> simp [q51, q1, q45, q29]

/-- A point on or beyond a supporting line can escape along an outward ray. -/
lemma q20 {K : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : x ∉ K) (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (f : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : 0 < f v) {M : ℝ}
    (hK : ∀ z ∈ K, f z ≤ M) : f x < M := by
  by_contra! h
  let R : Set (ℝ × ℝ) := (fun t : ℝ => x + t • v) '' Set.Ici 0
  have hR : IsPreconnected R :=
    (convex_Ici (0 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hxR : x ∈ R := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hRK : R ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    intro hz
    by_cases h0 : t = 0
    · exact hx (by simpa [h0] using hz)
    · have hM := hK _ hz
      simp only [map_add, map_smul, smul_eq_mul] at hM
      linarith [mul_pos (lt_of_le_of_ne ht (Ne.symm h0)) hv]
  have hBR := hb.subset (hR.subset_connectedComponentIn hxR hRK)
  have hBF := f.lipschitz.isBounded_image hBR
  have hI : Set.Ici (f x) ⊆ f '' R := by
    intro y hy
    change f x ≤ y at hy
    let t := (y - f x) / f v
    refine ⟨x + t • v, ⟨t, div_nonneg (sub_nonneg.mpr hy) hv.le, rfl⟩, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, t]
    field_simp [hv.ne']
    ring
  exact not_bddAbove_Ici (f x) (hBF.subset hI).bddAbove

lemma q10 {n : ℕ} {c : Fin n → ℤ × ℤ} {p : ℤ × ℤ}
    (hp : IsEnclosed n c p) (d : Fin 3) {L U : ℤ}
    (hL : ∀ i, L ≤ q1 d (c i)) (hU : ∀ i, q1 d (c i) ≤ U) :
    L < q1 d p ∧ q1 d p < U := by
  let f := q51 d
  let w : ℤ × ℤ := if d = 1 then (0, 1) else (1, 0)
  have hw : f (center w) = 1 := by
    fin_cases d <;> norm_num [f, w, q1]
  have hseg (i : Fin n) {z : ℝ × ℝ}
      (hz : z ∈ segment ℝ (center (c i)) (center (c (finRotate n i)))) :
      (L : ℝ) ≤ f z ∧ f z ≤ (U : ℝ) := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hLi : (L : ℝ) ≤ f (center (c i)) := by simpa [f] using hL i
    have hUi : f (center (c i)) ≤ (U : ℝ) := by simpa [f] using hU i
    have hLj : (L : ℝ) ≤ f (center (c (finRotate n i))) := by simpa [f] using hL _
    have hUj : f (center (c (finRotate n i))) ≤ (U : ℝ) := by simpa [f] using hU _
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · calc
        (L : ℝ) = a * L + b * L := by linear_combination -(L : ℝ) * hab
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hLi ha) (mul_le_mul_of_nonneg_left hLj hb)
    · calc
        _ ≤ a * U + b * U :=
          add_le_add (mul_le_mul_of_nonneg_left hUi ha) (mul_le_mul_of_nonneg_left hUj hb)
        _ = (U : ℝ) := by linear_combination (U : ℝ) * hab
  have hK (z : ℝ × ℝ) (hz : z ∈ curve n c) : (L : ℝ) ≤ f z ∧ f z ≤ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hseg i hi
  have hu := q20 hp.1 hp.2 f (center w) (by rw [hw]; norm_num)
    (fun z hz => (hK z hz).2)
  have hl := q20 hp.1 hp.2 (-f) (-center w)
    (by simp [hw]) (M := -(L : ℝ)) (fun z hz => by simpa using (hK z hz).1)
  exact ⟨by simpa [f] using hl, by simpa [f] using hu⟩

lemma q52 (c : Fin 0 → ℤ × ℤ) (p : ℤ × ℤ) :
    ¬ IsEnclosed 0 c p := by
  intro hp
  have h := q10 hp 0 (L := 0) (U := 0) (by intro i; exact i.elim0)
    (by intro i; exact i.elim0)
  omega

def q12 (A B : ℤ) : Finset (ℤ × ℤ) := Ioo 0 A ×ˢ Ioo 0 B

def q8 (k : ℤ) : Finset (ℤ × ℤ) :=
  (q12 k k).filter (fun p => p.1 + p.2 ≤ k)

def q3 (A B k l : ℤ) : Finset (ℤ × ℤ) :=
  (q12 A B).filter (fun p => k < p.1 + p.2 ∧ p.1 + p.2 < A + B - l)

@[simp] lemma q26 (p : ℤ × ℤ) (A B : ℤ) :
    p ∈ q12 A B ↔ (0 < p.1 ∧ p.1 < A) ∧ (0 < p.2 ∧ p.2 < B) := by
  simp [q12]

@[simp] lemma q13 (p : ℤ × ℤ) (k : ℤ) :
    p ∈ q8 k ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ k := by
  simp only [q8, mem_filter, q26]
  omega

@[simp] lemma q15 (p : ℤ × ℤ) (A B k l : ℤ) :
    p ∈ q3 A B k l ↔ (0 < p.1 ∧ p.1 < A) ∧ (0 < p.2 ∧ p.2 < B) ∧
      k < p.1 + p.2 ∧ p.1 + p.2 < A + B - l := by
  simp [q3, and_assoc]

lemma q46 (m : ℕ) :
    2 * ((q8 (m : ℤ)).card : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero =>
    have h : q8 0 = ∅ := by
      ext p
      simp only [q13, notMem_empty, iff_false]
      omega
    simp [h]
  | succ m ih =>
    let D : Finset (ℤ × ℤ) := (Icc 1 (m : ℤ)).map
      ⟨fun x => (x, (m : ℤ) + 1 - x), fun _ _ h => congrArg Prod.fst h⟩
    have memD (p : ℤ × ℤ) : p ∈ D ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 = (m : ℤ) + 1 := by
      rcases p with ⟨x, y⟩
      simp only [D, mem_map, mem_Icc]
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl, rfl⟩
        omega
      · intro hp
        refine ⟨x, ⟨by omega, by omega⟩, ?_⟩
        change (x, (m : ℤ) + 1 - x) = (x, y)
        exact Prod.ext rfl (by omega)
    have hsplit : q8 ((m : ℤ) + 1) = q8 (m : ℤ) ∪ D := by
      ext p
      simp only [q13, mem_union, memD]
      omega
    have hd : Disjoint (q8 (m : ℤ)) D := by
      rw [Finset.disjoint_left]
      intro p hp hq
      rw [q13] at hp
      rw [memD] at hq
      omega
    have hcard : (D.card : ℤ) = m := by
      simp only [D, card_map]
      rw [Int.card_Icc_of_le 1 (m : ℤ) (by omega)]
      omega
    push_cast
    rw [hsplit, card_union_of_disjoint hd]
    push_cast
    rw [hcard]
    nlinarith only [ih]

lemma q41 {k : ℤ} (h : 0 ≤ k) :
    2 * ((q8 k).card : ℤ) = k * (k - 1) := by
  simpa [Int.toNat_of_nonneg h] using q46 k.toNat

/-- Count a q43 q12 with two opposite triangular corners removed. -/
lemma q67 {A B k l : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B) (hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B)
    (hgap : k + l < A + B) :
    2 * ((q3 A B k l).card : ℤ) =
      2 * (A - 1) * (B - 1) - k * (k - 1) - l * (l - 1) := by
  let r (p : ℤ × ℤ) : ℤ × ℤ := (A - p.1, B - p.2)
  have rinv (p : ℤ × ℤ) : r (r p) = p := by simp [r]
  let U := (q8 l).map ⟨r, Function.LeftInverse.injective rinv⟩
  have memU (p : ℤ × ℤ) : p ∈ U ↔ r p ∈ q8 l := by
    simp only [U, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [rinv] using hq
    · exact fun h => ⟨r p, h, rinv p⟩
  have hsub : q8 k ∪ U ⊆ q12 A B := by
    intro p hp
    simp only [mem_union, q13, memU, q26, r] at hp ⊢
    omega
  have hd : Disjoint (q8 k) U := by
    rw [Finset.disjoint_left]
    intro p hp hu
    simp only [q13, memU, r] at hp hu
    omega
  have hhe : q3 A B k l = q12 A B \ (q8 k ∪ U) := by
    ext p
    simp only [q15, mem_sdiff, q26, mem_union, memU, q13, r]
    omega
  have hr : ((q12 A B).card : ℤ) = (A - 1) * (B - 1) := by
    simp only [q12, card_product, Nat.cast_mul, Int.card_Ioo_of_lt 0 A hA, Int.card_Ioo_of_lt 0 B hB, sub_zero]
  have hcount : (q3 A B k l).card + ((q8 k).card + (q8 l).card) =
      (q12 A B).card := by
    rw [hhe, card_sdiff_of_subset hsub, card_union_of_disjoint hd]
    have hs := card_le_card hsub
    rw [card_union_of_disjoint hd] at hs
    simp only [U, card_map] at hs ⊢
    omega
  have hcount' := congrArg (fun x : ℕ => (x : ℤ)) hcount
  push_cast at hcount'
  linarith only [hcount', hr, q41 hk.1, q41 hl.1]

def q2 (n : ℕ) : ℕ := if n < 6 then 0 else ((n - 3)^2 + 3) / 12

lemma q60 {A B k l : ℤ} {n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B) (hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B)
    (hgap : 2 ≤ A + B - k - l) (hp : 2 * (A + B) - k - l ≤ (n : ℤ))
    (hp0 : 6 ≤ 2 * (A + B) - k - l) : (q3 A B k l).card ≤ q2 n := by
  let P : ℤ := 2 * (A + B) - k - l
  have hn : 6 ≤ n := by omega
  have hcard := q67 hA hB hk hl (by omega : k + l < A + B)
  have hidentity :
      (P - 3)^2 + 3 - 12 * ((q3 A B k l).card : ℤ) =
        (3 * (A + B) - 2 * P)^2 + 3 * (A - B)^2 + 3 * (k - l)^2 := by
    dsimp [P]
    linear_combination -6 * hcard
  have hp' : P ≤ (n : ℤ) := hp
  have hP : 6 ≤ P := hp0
  have hmono : (P - 3)^2 ≤ ((n : ℤ) - 3)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℤ) - P by omega)
      (show 0 ≤ (n : ℤ) + P - 6 by omega)]
  have hle : 12 * ((q3 A B k l).card : ℤ) ≤ ((n : ℤ) - 3)^2 + 3 := by
    nlinarith only [hidentity, hmono, sq_nonneg (3 * (A + B) - 2 * P), sq_nonneg (A - B),
      sq_nonneg (k - l)]
  have hcast : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  rw [← hcast] at hle
  have hle' : 12 * (q3 A B k l).card ≤ (n - 3)^2 + 3 := by exact_mod_cast hle
  simp only [q2, if_neg (by omega : ¬ n < 6)]
  omega

lemma q27 {n : ℕ} {c : Fin n → ℤ × ℤ} (hc : IsClosedChain n c) :
    Nat.card {p : ℤ × ℤ // IsEnclosed n c p} ≤ q2 n := by
  classical
  by_cases hempty : IsEmpty {p : ℤ × ℤ // IsEnclosed n c p}
  · exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm ▸ Nat.zero_le _
  have ⟨p, hp⟩ := (not_isEmpty_iff.mp hempty).some
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    exact q52 _ p hp
  let i₀ : Fin n := ⟨0, hn⟩
  have hnonempty : (univ : Finset (Fin n)).Nonempty := ⟨i₀, mem_univ _⟩
  have hmin (d : Fin 3) : ∃ i : Fin n, ∀ j, q1 d (c i) ≤ q1 d (c j) := by
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => q1 d (c j)) hnonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  have hmax (d : Fin 3) : ∃ i : Fin n, ∀ j, q1 d (c j) ≤ q1 d (c i) := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => q1 d (c j)) hnonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose iMin hMin using hmin
  choose iMax hMax using hmax
  let L (d : Fin 3) := q1 d (c (iMin d))
  let U (d : Fin 3) := q1 d (c (iMax d))
  have hL (d : Fin 3) (i : Fin n) : L d ≤ q1 d (c i) := hMin d i
  have hU (d : Fin 3) (i : Fin n) : q1 d (c i) ≤ U d := hMax d i
  have hW : (∑ d : Fin 3, (U d - L d)) ≤ (n : ℤ) := by
    have hb (d : Fin 3) := q65 n (fun i => q1 d (c i)) (iMin d) (iMax d)
    have hb' : (∑ d : Fin 3, 2 * (U d - L d)) ≤
        ∑ d : Fin 3, ∑ i : Fin n, |q1 d (c (finRotate n i)) - q1 d (c i)| :=
      sum_le_sum fun d _ => hb d
    rw [← mul_sum, sum_comm] at hb'
    simp only [q57 _ _ (hc.2 _), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb'
    omega
  let A := U 0 - L 0
  let B := U 1 - L 1
  let k := L 2 - L 0 - L 1
  let l := U 0 + U 1 - U 2
  have hsum : 2 * (A+B) - k - l ≤ (n : ℤ) := by
    rw [Fin.sum_univ_three] at hW
    dsimp [A, B, k, l]
    omega
  have hstrip (z : ℤ × ℤ) (hz : IsEnclosed n c z) :
      z.1 - L 0 > 0 ∧ z.1 - L 0 < A ∧ z.2 - L 1 > 0 ∧ z.2 - L 1 < B ∧
      k < (z.1 - L 0) + (z.2 - L 1) ∧ (z.1 - L 0) + (z.2 - L 1) < A+B-l := by
    have h0 := q10 hz 0 (hL 0) (hU 0)
    have h1 := q10 hz 1 (hL 1) (hU 1)
    have h2 := q10 hz 2 (hL 2) (hU 2)
    change L 0 < z.1 ∧ z.1 < U 0 at h0
    change L 1 < z.2 ∧ z.2 < U 1 at h1
    change L 2 < z.1 + z.2 ∧ z.1 + z.2 < U 2 at h2
    dsimp [A, B, k, l]
    omega
  have hloX (i : Fin n) : L 0 ≤ (c i).1 := hL 0 i
  have hloY (i : Fin n) : L 1 ≤ (c i).2 := hL 1 i
  have hloS (i : Fin n) : L 2 ≤ (c i).1 + (c i).2 := hL 2 i
  have hhiX (i : Fin n) : (c i).1 ≤ U 0 := hU 0 i
  have hhiY (i : Fin n) : (c i).2 ≤ U 1 := hU 1 i
  have hhiS (i : Fin n) : (c i).1 + (c i).2 ≤ U 2 := hU 2 i
  have hk : 0 ≤ k ∧ k ≤ A ∧ k ≤ B := by
    have h0 : L 2 = (c (iMin 2)).1 + (c (iMin 2)).2 := rfl
    have h1 : L 0 = (c (iMin 0)).1 := rfl
    have h2 : L 1 = (c (iMin 1)).2 := rfl
    dsimp [k, A, B]
    have := hloX (iMin 2)
    have := hloY (iMin 2)
    have := hloS (iMin 0)
    have := hloS (iMin 1)
    have := hhiX (iMin 1)
    have := hhiY (iMin 0)
    omega
  have hl : 0 ≤ l ∧ l ≤ A ∧ l ≤ B := by
    have h0 : U 2 = (c (iMax 2)).1 + (c (iMax 2)).2 := rfl
    have h1 : U 0 = (c (iMax 0)).1 := rfl
    have h2 : U 1 = (c (iMax 1)).2 := rfl
    dsimp [l, A, B]
    have := hhiX (iMax 2)
    have := hhiY (iMax 2)
    have := hhiS (iMax 0)
    have := hhiS (iMax 1)
    have := hloX (iMax 1)
    have := hloY (iMax 0)
    omega
  have hspec := hstrip p hp
  have hgap : 2 ≤ A+B-k-l := by omega
  have hp0 : 6 ≤ 2 * (A+B) - k - l := by omega
  let emb : {z : ℤ × ℤ // IsEnclosed n c z} → ↥(q3 A B k l) := fun z =>
    ⟨(z.1.1 - L 0, z.1.2 - L 1), by
      rw [q15]
      have := hstrip z.1 z.2
      dsimp
      tauto⟩
  have hinj : Function.Injective emb := by
    intro x y he
    apply Subtype.ext
    have hxy := congrArg Subtype.val he
    change (x.1.1 - L 0, x.1.2 - L 1) = (y.1.1 - L 0, y.1.2 - L 1) at hxy
    rw [Prod.mk.injEq] at hxy
    apply Prod.ext <;> omega
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_eq_fintype_card (α := ↥(q3 A B k l)), Fintype.card_coe] at hle
  exact hle.trans (q60 (by omega) (by omega) hk hl hgap hsum hp0)

lemma q37 (n : ℕ) : a n ≤ q2 n := by
  apply csSup_le'
  rintro m ⟨c, hc, rfl⟩
  exact q27 hc

def q7 (m : ℕ) := {p : ℕ × ℕ × ℕ // p.1 + 2 * p.2.1 + 3 * p.2.2 = m}

instance (m : ℕ) : Finite (q7 m) := by
  let f (p : q7 m) : Fin (m+1) × Fin (m+1) × Fin (m+1) :=
    (⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2.1, by have := p.2; omega⟩,
      ⟨p.1.2.2, by have := p.2; omega⟩)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  have h1 := congrArg (fun q => q.1.val) h
  have h2 := congrArg (fun q => q.2.1.val) h
  have h3 := congrArg (fun q => q.2.2.val) h
  exact Prod.ext h1 (Prod.ext h2 h3)

def q17 {m : ℕ} (p : q7 m) : List ℕ :=
  [p.1.2.2, p.1.2.1 + p.1.2.2, p.1.1 + p.1.2.1 + p.1.2.2]

def q66 {m : ℕ} (p : q7 m) : {π : Nat.Partition m // π.parts.card ≤ 3} := by
  let s : Multiset ℕ := q17 p
  have hs : s.sum = m := by
    have hp := p.2
    simp [s, q17]
    omega
  refine ⟨Nat.Partition.ofSums m s hs, ?_⟩
  exact (Multiset.card_le_card (Multiset.filter_le (· ≠ 0) s)).trans (by simp [s, q17])

lemma q21 {s t : Multiset ℕ} (hc : s.card = t.card)
    (hf : s.filter (· ≠ 0) = t.filter (· ≠ 0)) : s = t := by
  let s₀ := s.filter (fun x => ¬ x ≠ 0)
  let t₀ := t.filter (fun x => ¬ x ≠ 0)
  have hs : s.filter (· ≠ 0) + s₀ = s := Multiset.filter_add_not _ _
  have ht : t.filter (· ≠ 0) + t₀ = t := Multiset.filter_add_not _ _
  have hsc := congrArg Multiset.card hs
  have htc := congrArg Multiset.card ht
  rw [Multiset.card_add, hf] at hsc
  rw [Multiset.card_add] at htc
  have h0 : s₀.card = t₀.card := by omega
  have he (z : Multiset ℕ) : (z.filter (fun x => ¬ x ≠ 0)) =
      Multiset.replicate (z.filter (fun x => ¬ x ≠ 0)).card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro j hj
    exact not_ne_iff.mp (Multiset.mem_filter.mp hj).2
  rw [← hs, ← ht, hf]
  change _ + s.filter (fun x => ¬ x ≠ 0) = _ + t.filter (fun x => ¬ x ≠ 0)
  rw [he s, he t, show (s.filter (fun x => ¬ x ≠ 0)).card = _ from h0]

lemma q30 (m : ℕ) : Function.Bijective (@q66 m) := by
  constructor
  · intro p q hpq
    have hf := congrArg (fun x : {π : Nat.Partition m // π.parts.card ≤ 3} => x.1.parts) hpq
    change (↑(q17 p) : Multiset ℕ).filter (· ≠ 0) =
      (↑(q17 q) : Multiset ℕ).filter (· ≠ 0) at hf
    have hperm := Multiset.coe_eq_coe.mp (q21 (by simp [q17]) hf)
    have hsorted (x : q7 m) : (q17 x).Pairwise (· ≤ ·) := by
      simp [q17, List.pairwise_cons]
    have he := List.Perm.eq_of_pairwise' (hsorted p) (hsorted q) hperm
    simp only [q17, List.cons.injEq, and_true] at he
    apply Subtype.ext
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · intro π
    let s := π.1.parts + Multiset.replicate (3 - π.1.parts.card) 0
    have hcard : s.card = 3 := by
      simpa [s] using (Nat.add_sub_of_le π.2)
    have hsum : s.sum = m := by simp [s, π.1.parts_sum]
    have hf : s.filter (· ≠ 0) = π.1.parts := by
      have h₁ : π.1.parts.filter (· ≠ 0) = π.1.parts :=
        Multiset.filter_eq_self.mpr fun _ h => (π.1.parts_pos h).ne'
      have h₂ : (Multiset.replicate (3 - π.1.parts.card) 0).filter (· ≠ 0) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        exact not_not_intro (Multiset.eq_of_mem_replicate ha)
      dsimp only [s]
      rw [Multiset.filter_add, h₁, h₂, add_zero]
    have hlen : (s.sort (· ≤ ·)).length = 3 := by simpa using hcard
    obtain ⟨x, y, z, hs⟩ := List.length_eq_three.mp hlen
    have horder := Multiset.pairwise_sort s (· ≤ ·)
    rw [hs] at horder
    simp [List.pairwise_cons] at horder
    have hcoe := Multiset.sort_eq s (· ≤ ·)
    rw [hs] at hcoe
    have hs' := congrArg Multiset.sum hcoe
    simp [hsum] at hs'
    let p : q7 m := ⟨(z-y, y-x, x), by change z-y + 2*(y-x) + 3*x = m; omega⟩
    refine ⟨p, Subtype.ext (Nat.Partition.ext ?_)⟩
    change (↑(q17 p) : Multiset ℕ).filter (· ≠ 0) = π.1.parts
    rw [← hf, ← hcoe]
    congr 2
    simp only [q17, p, List.cons.injEq, and_true, true_and]
    omega

lemma q35 (m : ℕ) : A001399 m = Nat.card (q7 m) := by
  let e : ↥(univ.filter (fun π : Nat.Partition m => π.parts.card ≤ 3)) ≃
      {π : Nat.Partition m // π.parts.card ≤ 3} :=
    Equiv.subtypeEquivRight (by simp)
  calc
    A001399 m = Nat.card ↥(univ.filter (fun π : Nat.Partition m => π.parts.card ≤ 3)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, A001399]
    _ = Nat.card _ := Nat.card_congr (e.trans (Equiv.ofBijective _ (q30 m)).symm)

/-- Increase the smallest padded part by two, then count the two leftover slices. -/
lemma q62 (m : ℕ) :
    Nat.card (q7 (m+6)) = Nat.card (q7 m) + (m+6) := by
  let f : q7 m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) → q7 (m+6)
    | .inl p => ⟨(p.1.1, p.1.2.1, p.1.2.2 + 2), by
        have := p.2
        change p.1.1 + 2 * p.1.2.1 + 3 * (p.1.2.2 + 2) = m + 6
        omega⟩
    | .inr (.inl j) => ⟨(m+6-2*j.val, j.val, 0), by
        have := j.isLt
        change m + 6 - 2 * j.val + 2 * j.val + 3 * 0 = m + 6
        omega⟩
    | .inr (.inr j) => ⟨(m+3-2*j.val, j.val, 1), by
        have := j.isLt
        change m + 3 - 2 * j.val + 2 * j.val + 3 * 1 = m + 6
        omega⟩
  let g (p : q7 (m+6)) : q7 m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) :=
    if h0 : p.1.2.2 = 0 then .inr (.inl ⟨p.1.2.1, by have := p.2; omega⟩)
    else if h1 : p.1.2.2 = 1 then .inr (.inr ⟨p.1.2.1, by have := p.2; omega⟩)
    else .inl ⟨(p.1.1, p.1.2.1, p.1.2.2 - 2), by
      have := p.2
      change p.1.1 + 2 * p.1.2.1 + 3 * (p.1.2.2 - 2) = m
      omega⟩
  let e : q7 m ⊕ (Fin ((m+6)/2+1) ⊕ Fin ((m+3)/2+1)) ≃ q7 (m+6) :=
    { toFun := f, invFun := g, left_inv := by
        rintro (p | j | j)
        · simp [f, g]
          rfl
        · simp [f, g]
        · simp [f, g]
      right_inv := by
        intro p
        have hp := p.2
        dsimp [g]
        split_ifs with h0 h1 <;> apply Subtype.ext <;> dsimp [f]
        all_goals
          apply Prod.ext
          · dsimp <;> omega
          · apply Prod.ext
            · rfl
            · dsimp; omega }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  omega

def q22 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (m+1)) ×ˢ ((range (m+1)) ×ˢ (range (m+1)))).filter
    (fun p => p.1 + 2 * p.2.1 + 3 * p.2.2 = m)

lemma q38 (m : ℕ) : Nat.card (q7 m) = (q22 m).card := by
  let e : ↥(q22 m) ≃ q7 m := Equiv.subtypeEquivRight (by
    intro p
    simp only [q22, mem_filter, mem_product, mem_range]
    omega)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma q47 (m : ℕ) : A001399 m = ((m + 3)^2 + 3) / 12 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 6
    · rw [q35, q38]
      interval_cases m <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      have step : A001399 (k+6) = A001399 k + (k+6) := by
        simp only [q35, q62]
      rw [step, ih k (by omega)]
      have eq : (k + 6 + 3)^2 + 3 = ((k + 3)^2 + 3) + (k + 6) * 12 := by ring
      rw [eq, Nat.add_mul_div_right _ _ (by decide : 0 < 12)]

lemma q31 (n : ℕ) : q2 n = if n < 6 then 0 else A001399 (n-6) := by
  unfold q2
  split_ifs with h
  · rfl
  · rw [q47, show n - 6 + 3 = n - 3 by omega]

/-- The box `[0,A] × [0,B]` with two corners cut off by diagonal lines. -/
structure q14 where
  A : ℤ
  B : ℤ
  k : ℤ
  l : ℤ
  hA : 0 < A
  hB : 0 < B
  hk : 0 ≤ k ∧ k < A ∧ k < B
  hl : 0 ≤ l ∧ l < A ∧ l < B

namespace q14

variable (H : q14)

def q0 : ℤ := 2 * (H.A + H.B) - H.k - H.l

def q6 (s : Fin 6) : ℤ :=
  ![0, H.A-H.k, H.A-H.k+H.B-H.l, H.A-H.k+H.B,
    2*H.A+H.B-H.k-H.l, H.q0-H.k] s

def length (s : Fin 6) : ℤ :=
  ![H.A-H.k, H.B-H.l, H.l, H.A-H.l, H.B-H.k, H.k] s

def q16 (s : Fin 6) : ℤ × ℤ :=
  ![(H.k, 0), (H.A, 0), (H.A, H.B-H.l), (H.A-H.l, H.B), (0, H.B), (0, H.k)] s

def q5 (s : Fin 6) : ℤ × ℤ :=
  ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] s

def q23 (t : ℤ) : ℤ × ℤ :=
  if t < H.q6 1 then (H.k+t, 0)
  else if t < H.q6 2 then (H.A, t-H.q6 1)
  else if t < H.q6 3 then (H.A-(t-H.q6 2), H.B-H.l+(t-H.q6 2))
  else if t < H.q6 4 then (H.A-H.l-(t-H.q6 3), H.B)
  else if t < H.q6 5 then (0, H.B-(t-H.q6 4))
  else (t-H.q6 5, H.k-(t-H.q6 5))

lemma q63 : 0 < H.q0 := by
  have := H.hk
  have := H.hl
  unfold q0
  omega

lemma q56 (s : Fin 6) :
    0 ≤ H.q6 s ∧ 0 ≤ H.length s ∧ H.q6 s + H.length s ≤ H.q0 := by
  have := H.hk
  have := H.hl
  fin_cases s <;> dsimp [q6, length, q0] <;> omega

lemma q32 (t : ℤ) (ht : 0 ≤ t) (ht' : t < H.q0) :
    ∃ s : Fin 6, H.q6 s ≤ t ∧ t < H.q6 s + H.length s := by
  have h₀ : H.q6 0 ≤ t := ht
  by_contra! h
  have h0 := h 0 h₀
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  dsimp [q6, length, q0] at h0 h1 h2 h3 h4 h5 ht'
  omega

lemma q11 (s : Fin 6) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.length s) :
    H.q23 (H.q6 s + j) = H.q16 s + j • q5 s := by
  have := H.hk
  have := H.hl
  unfold q23
  split_ifs <;> fin_cases s <;>
    dsimp [q6, length, q0, q16, q5] at * <;>
    apply Prod.ext <;> (try dsimp) <;> omega

lemma q42 : H.q23 H.q0 = H.q23 0 := by
  have h₀ := H.q11 0 0 le_rfl (H.q56 0).2.1
  have h₁ := H.q11 5 H.k H.hk.1 (by rfl)
  dsimp [q6, q16, q5, length] at h₀ h₁
  rw [show H.q0 - H.k + H.k = H.q0 by omega] at h₁
  rw [h₀, h₁]
  apply Prod.ext <;> dsimp <;> omega

lemma q69 {t u : ℤ} (ht : 0 ≤ t) (ht' : t < H.q0)
    (hu : 0 ≤ u) (hu' : u < H.q0) (he : H.q23 t = H.q23 u) : t = u := by
  have := H.hk
  have := H.hl
  obtain ⟨s, hs, hs'⟩ := H.q32 t ht ht'
  obtain ⟨v, hv, hv'⟩ := H.q32 u hu hu'
  have et := H.q11 s (t-H.q6 s) (by omega) (by omega)
  have eu := H.q11 v (u-H.q6 v) (by omega) (by omega)
  rw [show H.q6 s + (t-H.q6 s) = t by omega] at et
  rw [show H.q6 v + (u-H.q6 v) = u by omega] at eu
  rw [et, eu] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  clear he et eu
  fin_cases s <;> fin_cases v <;>
    dsimp [q6, length, q0, q16, q5] at hx hy hs hs' hv hv' <;> omega

def q18 (n : ℕ) (i : Fin n) : ℤ × ℤ := H.q23 i.val

lemma q53 {n : ℕ} (hn : (n : ℤ) = H.q0) (i : Fin n) :
    H.q18 n (finRotate n i) = H.q23 ((i.val : ℤ) + 1) := by
  unfold q18
  rw [q59]
  split_ifs with h
  · have h' : (i.val : ℤ) + 1 = H.q0 := by omega
    rw [h']
    exact H.q42.symm
  · push_cast
    rfl

lemma q73 (p q : ℤ × ℤ) (s : Fin 6) (h : q - p = q5 s) : Touch p q := by
  rw [Touch, h]
  fin_cases s <;> simp [q5]

lemma q70 {n : ℕ} (hn : (n : ℤ) = H.q0) :
    IsClosedChain n (H.q18 n) := by
  constructor
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have he := H.q69 (t := (i.val : ℤ)) (u := (j.val : ℤ))
      (by omega) (by omega) (by omega) (by omega) h
    exact_mod_cast he
  · intro i
    rw [H.q53 hn]
    have hi := i.isLt
    obtain ⟨s, hs, hs'⟩ := H.q32 i.val (by omega) (by omega)
    let j : ℤ := (i.val : ℤ) - H.q6 s
    have he : (i.val : ℤ) = H.q6 s + j := by dsimp [j]; omega
    have he' : (i.val : ℤ) + 1 = H.q6 s + (j + 1) := by omega
    unfold q18
    rw [he', he, H.q11 s j (by dsimp [j]; omega) (by dsimp [j]; omega),
      H.q11 s (j+1) (by dsimp [j]; omega) (by dsimp [j]; omega)]
    apply q73 _ _ s
    rw [add_smul, one_smul]
    abel

end q14

lemma q54 (z : ℝ × ℝ) :
    q19 z * (Real.sqrt 3 / 2) = z.2 := by
  have hr : Real.sqrt 3 / 2 ≠ 0 := by positivity
  change ((Real.sqrt 3 / 2)⁻¹ * z.2) * (Real.sqrt 3 / 2) = z.2
  field_simp [hr]

lemma q55 (z : ℝ × ℝ) : q33 z + q19 z / 2 = z.1 := by
  change (z.1 - (1 / 2 : ℝ) * q19 z) + q19 z / 2 = z.1
  ring

def q64 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := q33.prod q19

lemma q68 : Function.Injective q64 := by
  intro z w h
  have hx : q33 z = q33 w := congrArg Prod.fst h
  have hy : q19 z = q19 w := congrArg Prod.snd h
  apply Prod.ext
  · rw [← q55 z, ← q55 w, hx, hy]
  · rw [← q54 z, ← q54 w, hy]

@[simp] lemma q36 (p : ℤ × ℤ) : q64 (center p) = ((p.1 : ℝ), (p.2 : ℝ)) :=
  Prod.ext (q45 p) (q29 p)

namespace q14

variable (H : q14)

def q71 (xy : ℝ × ℝ) : Prop :=
  0 ≤ xy.1 ∧ xy.1 ≤ H.A ∧ 0 ≤ xy.2 ∧ xy.2 ≤ H.B ∧
    (H.k : ℝ) ≤ xy.1 + xy.2 ∧ xy.1 + xy.2 ≤ (H.A : ℝ) + H.B - H.l

def q43 (xy : ℝ × ℝ) : Prop :=
  0 < xy.1 ∧ xy.1 < H.A ∧ 0 < xy.2 ∧ xy.2 < H.B ∧
    (H.k : ℝ) < xy.1 + xy.2 ∧ xy.1 + xy.2 < (H.A : ℝ) + H.B - H.l

def q4 (s : Fin 6) (t : ℝ) : ℝ × ℝ :=
  ((H.q16 s).1 + t * (q5 s).1, (H.q16 s).2 + t * (q5 s).2)

lemma q48 (s : Fin 6) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ H.length s) :
    H.q71 (H.q4 s t) ∧ ¬ H.q43 (H.q4 s t) := by
  obtain ⟨hk0, hkA, hkB⟩ := H.hk
  obtain ⟨hl0, hlA, hlB⟩ := H.hl
  have hk0' : (0 : ℝ) ≤ H.k := by exact_mod_cast hk0
  have hkA' : (H.k : ℝ) < H.A := by exact_mod_cast hkA
  have hkB' : (H.k : ℝ) < H.B := by exact_mod_cast hkB
  have hl0' : (0 : ℝ) ≤ H.l := by exact_mod_cast hl0
  have hlA' : (H.l : ℝ) < H.A := by exact_mod_cast hlA
  have hlB' : (H.l : ℝ) < H.B := by exact_mod_cast hlB
  fin_cases s <;> dsimp [q4, q16, q5, length, q71, q43] at ht' ⊢ <;>
    push_cast at ht' ⊢ <;> constructor
  all_goals first | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith) |
    (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩; linarith)

lemma q49 {xy : ℝ × ℝ} (hw : H.q71 xy) (hs : ¬ H.q43 xy) :
    ∃ (s : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ H.length s ∧ xy = H.q4 s t := by
  rcases hw with ⟨hx0, hxA, hy0, hyB, hsum₀, hsum₁⟩
  have he : xy.2 = 0 ∨ xy.1 = H.A ∨ xy.1 + xy.2 = (H.A : ℝ) + H.B - H.l ∨
      xy.2 = H.B ∨ xy.1 = 0 ∨ xy.1 + xy.2 = H.k := by
    by_contra! h
    apply hs
    exact ⟨lt_of_le_of_ne hx0 h.2.2.2.2.1.symm, lt_of_le_of_ne hxA h.2.1,
      lt_of_le_of_ne hy0 h.1.symm, lt_of_le_of_ne hyB h.2.2.2.1,
      lt_of_le_of_ne hsum₀ h.2.2.2.2.2.symm, lt_of_le_of_ne hsum₁ h.2.2.1⟩
  rcases he with h | h | h | h | h | h
  · refine ⟨0, xy.1 - H.k, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)
  · refine ⟨1, xy.2, hy0, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)
  · refine ⟨2, H.A - xy.1, by linarith, ?_, ?_⟩
    · dsimp [length]; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)
  · refine ⟨3, H.A - H.l - xy.1, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)
  · refine ⟨4, H.B - xy.2, by linarith, ?_, ?_⟩
    · dsimp [length]; push_cast; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)
  · refine ⟨5, xy.1, hx0, ?_, ?_⟩
    · dsimp [length]; linarith
    · apply Prod.ext <;> (dsimp [q4, q16, q5]; push_cast; linarith)

lemma q9 (s : Fin 6) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.length s) :
    q64 (center (H.q23 (H.q6 s + j))) = H.q4 s j := by
  rw [H.q11 s j hj hj', q36]
  apply Prod.ext
  · change (((H.q16 s).1 + j * (q5 s).1 : ℤ) : ℝ) = _
    push_cast
    rfl
  · change (((H.q16 s).2 + j * (q5 s).2 : ℤ) : ℝ) = _
    push_cast
    rfl

lemma q34 (s : Fin 6) (u v t : ℝ) :
    (1 - t) • H.q4 s u + t • H.q4 s v = H.q4 s ((1 - t) * u + t * v) := by
  apply Prod.ext
  · change (1-t) * (H.q4 s u).1 + t * (H.q4 s v).1 = _
    dsimp [q4]
    ring
  · change (1-t) * (H.q4 s u).2 + t * (H.q4 s v).2 = _
    dsimp [q4]
    ring

lemma q28 {n : ℕ} (hn : (n : ℤ) = H.q0)
    (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ H.q0) : center (H.q23 j) ∈ curve n (H.q18 n) := by
  have h (u : ℤ) (hu : 0 ≤ u) (hu' : u < H.q0) :
      center (H.q23 u) ∈ curve n (H.q18 n) := by
    let i : Fin n := ⟨u.toNat, by omega⟩
    have he : (i.val : ℤ) = u := by dsimp [i]; omega
    have hmem : center (H.q18 n i) ∈ curve n (H.q18 n) :=
      Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
    simpa only [q18, he] using hmem
  by_cases hh : j = H.q0
  · rw [hh, H.q42]
    exact h 0 (by omega) H.q63
  · exact h j hj (by omega)

lemma q44 {n : ℕ} (hn : (n : ℤ) = H.q0) (s : Fin 6)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H.length s) {z : ℝ × ℝ} (hz : q64 z = H.q4 s t) :
    z ∈ curve n (H.q18 n) := by
  obtain ⟨hs0, hs1, hs2⟩ := H.q56 s
  rcases lt_or_eq_of_le ht' with hlt | he
  · let j : ℤ := ⌊t⌋
    have hj0 : 0 ≤ j := Int.le_floor.mpr (by simpa using ht)
    have hjlt : j < H.length s := by
      exact_mod_cast (Int.floor_le t).trans_lt hlt
    have hjle : j + 1 ≤ H.length s := by omega
    let i : Fin n := ⟨(H.q6 s + j).toNat, by omega⟩
    have hi : (i.val : ℤ) = H.q6 s + j := by dsimp [i]; omega
    let r : ℝ := t - j
    have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), by change t - (⌊t⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one t]⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [segment_eq_image]
    refine ⟨r, hr, q68 ?_⟩
    rw [map_add, map_smul, map_smul, H.q53 hn, q18, hi, add_assoc,
      H.q9 s j hj0 (by omega), H.q9 s (j+1) (by omega) hjle,
      H.q34, hz]
    congr 1
    push_cast
    dsimp [r]
    ring
  · have h := H.q9 s (H.length s) hs1 le_rfl
    rw [he, ← h] at hz
    rw [q68 hz]
    exact H.q28 hn _ (by omega) hs2

/-- Subdividing each side at lattice points sweeps out the full polygon boundary. -/
lemma q24 {n : ℕ} (hn : (n : ℤ) = H.q0) (z : ℝ × ℝ) :
    z ∈ curve n (H.q18 n) ↔ H.q71 (q64 z) ∧ ¬ H.q43 (q64 z) := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [segment_eq_image] at hi
    obtain ⟨r, hr, rfl⟩ := hi
    have hi' := i.isLt
    obtain ⟨s, hs₀, hs₁⟩ := H.q32 i.val (by omega) (by omega)
    let j : ℤ := (i.val : ℤ) - H.q6 s
    have he : (i.val : ℤ) = H.q6 s + j := by dsimp [j]; omega
    have he' : (i.val : ℤ) + 1 = H.q6 s + (j + 1) := by omega
    have hj₀ : 0 ≤ j := by dsimp [j]; omega
    have hj₁ : j + 1 ≤ H.length s := by dsimp [j]; omega
    rw [map_add, map_smul, map_smul, H.q53 hn, q18, he', he,
      H.q9 s j hj₀ (by omega), H.q9 s (j+1) (by omega) hj₁,
      H.q34]
    have hr₀ := hr.1
    have hr₁ := hr.2
    have ht₀ : (0 : ℝ) ≤ j := by exact_mod_cast hj₀
    have ht₁ : (j : ℝ) + 1 ≤ H.length s := by exact_mod_cast hj₁
    apply H.q48 s
    · push_cast
      linarith
    · push_cast
      linarith
  · rintro ⟨hw, hs⟩
    obtain ⟨s, t, ht, ht', h⟩ := H.q49 hw hs
    exact H.q44 hn s ht ht' h

end q14

namespace q14

variable (H : q14)

lemma q58 {n : ℕ} (hn : (n : ℤ) = H.q0) (p : ℤ × ℤ)
    (hp : H.q43 (q64 (center p))) : IsEnclosed n (H.q18 n) p := by
  let U : Set (ℝ × ℝ) := {z | H.q43 (q64 z)}
  let V : Set (ℝ × ℝ) := {z | H.q71 (q64 z)}
  have hX : Continuous (fun z => q33 z) := q33.continuous
  have hY : Continuous (fun z => q19 z) := q19.continuous
  have hS : Continuous (fun z => q33 z + q19 z) := hX.add hY
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hX).inter ((isOpen_lt hX continuous_const).inter
      ((isOpen_lt continuous_const hY).inter ((isOpen_lt hY continuous_const).inter
        ((isOpen_lt continuous_const hS).inter (isOpen_lt hS continuous_const)))))
  have hV : IsClosed V :=
    (isClosed_le continuous_const hX).inter ((isClosed_le hX continuous_const).inter
      ((isClosed_le continuous_const hY).inter ((isClosed_le hY continuous_const).inter
        ((isClosed_le continuous_const hS).inter (isClosed_le hS continuous_const)))))
  have hUV : U ⊆ V := by
    rintro z ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le, h₆.le⟩
  have hB : Bornology.IsBounded V := by
    have hs : V ⊆ Set.Icc (0 : ℝ) ((H.A : ℝ) + H.B / 2) ×ˢ
        Set.Icc (0 : ℝ) ((H.B : ℝ) * (Real.sqrt 3 / 2)) := by
      rintro z ⟨hx0, hx1, hy0, hy1, _, _⟩
      change 0 ≤ q33 z at hx0
      change q33 z ≤ (H.A : ℝ) at hx1
      change 0 ≤ q19 z at hy0
      change q19 z ≤ (H.B : ℝ) at hy1
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, ← q55 z, ← q54 z]
      have hr : 0 ≤ Real.sqrt 3 / 2 := by positivity
      exact ⟨⟨by linarith, by linarith⟩,
        ⟨mul_nonneg hy0 hr, mul_le_mul_of_nonneg_right hy1 hr⟩⟩
    exact ((Metric.isBounded_Icc _ _).prod (Metric.isBounded_Icc _ _)).subset hs
  have hoff : center p ∉ curve n (H.q18 n) := fun h => ((H.q24 hn _).mp h).2 hp
  refine ⟨hoff, hB.subset (Set.Subset.trans ?_ hUV)⟩
  apply IsPreconnected.subset_left_of_subset_union hU hV.isOpen_compl
  · exact Set.disjoint_left.mpr fun _ hz hzc => hzc (hUV hz)
  · intro z hz
    have hzc := connectedComponentIn_subset _ _ hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr fun hzV => hzc ((H.q24 hn z).mpr ⟨hzV, hzU⟩)
  · exact ⟨center p, mem_connectedComponentIn hoff, hp⟩
  · exact isPreconnected_connectedComponentIn

lemma q74 {n : ℕ} (hn : (n : ℤ) = H.q0) :
    Nat.card {p : ℤ × ℤ // IsEnclosed n (H.q18 n) p} = (q3 H.A H.B H.k H.l).card := by
  have hverts (i : Fin n) : H.q71 (q64 (center (H.q18 n i))) :=
    ((H.q24 hn _).mp (Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)).1
  have hv (i : Fin n) :
      0 ≤ (H.q18 n i).1 ∧ (H.q18 n i).1 ≤ H.A ∧ 0 ≤ (H.q18 n i).2 ∧
      (H.q18 n i).2 ≤ H.B ∧ H.k ≤ (H.q18 n i).1 + (H.q18 n i).2 ∧
      (H.q18 n i).1 + (H.q18 n i).2 ≤ H.A + H.B - H.l := by
    have h := hverts i
    rw [q36] at h
    dsimp only [q71, Prod.fst, Prod.snd] at h
    exact_mod_cast h
  have hiff (p : ℤ × ℤ) : IsEnclosed n (H.q18 n) p ↔ p ∈ q3 H.A H.B H.k H.l := by
    constructor
    · intro hp
      have hx := q10 hp 0 (L := 0) (U := H.A) (fun i => (hv i).1)
        (fun i => (hv i).2.1)
      have hy := q10 hp 1 (L := 0) (U := H.B) (fun i => (hv i).2.2.1)
        (fun i => (hv i).2.2.2.1)
      have hs := q10 hp 2 (L := H.k) (U := H.A+H.B-H.l) (fun i => (hv i).2.2.2.2.1)
        (fun i => (hv i).2.2.2.2.2)
      exact (q15 _ _ _ _ _).mpr ⟨hx, hy, hs⟩
    · intro hp
      apply H.q58 hn
      rw [q15] at hp
      rw [q36]
      unfold q43
      push_cast
      exact_mod_cast (show 0 < p.1 ∧ p.1 < H.A ∧ 0 < p.2 ∧ p.2 < H.B ∧
        H.k < p.1 + p.2 ∧ p.1 + p.2 < H.A + H.B - H.l from
          ⟨hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2⟩)
  let e : {p : ℤ × ℤ // IsEnclosed n (H.q18 n) p} ≃ ↥(q3 H.A H.B H.k H.l) :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end q14

/-- The six choices of corner cuts and side widths for the six q0 residues. -/
def q25 (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) : q14 := by
  let A := ![2*q, 2*q, 2*q, 2*q+1, 2*q+1, 2*q+1] r
  let B := ![2*q, 2*q, 2*q+1, 2*q+1, 2*q+1, 2*q+2] r
  let k := ![q, q-1, q, q, q, q] r
  let l := ![q, q, q, q+1, q, q+1] r
  refine ⟨A, B, k, l, ?_, ?_, ?_, ?_⟩ <;> fin_cases r <;> dsimp [A, B, k, l] <;> omega

lemma q50 (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) :
    (q25 q hq r).q0 = 6*q + (r.val : ℤ) := by
  fin_cases r <;> dsimp [q25, q14.q0] <;> omega

lemma q61 (q : ℤ) (hq : 1 ≤ q) (r : Fin 6) :
    let H := q25 q hq r
    (3*(H.A+H.B) - 2*H.q0)^2 + 3*(H.A-H.B)^2 + 3*(H.k-H.l)^2 < 12 := by
  fin_cases r <;> dsimp [q25, q14.q0] <;> ring_nf <;> norm_num

lemma q39 (n : ℕ) : q2 n ≤ a n := by
  by_cases hn : n < 6
  · simp [q2, hn]
  let q : ℤ := (n / 6 : ℕ)
  have hq : 1 ≤ q := by dsimp [q]; omega
  let r : Fin 6 := ⟨n % 6, Nat.mod_lt n (by decide)⟩
  let H := q25 q hq r
  have hnP : (n : ℤ) = H.q0 := by
    rw [q50]
    dsimp [q, r]
    omega
  let F := q3 H.A H.B H.k H.l
  have hc : 2 * (F.card : ℤ) = 2 * (H.A - 1) * (H.B - 1) - H.k * (H.k - 1) -
      H.l * (H.l - 1) := q67 H.hA H.hB ⟨H.hk.1, H.hk.2.1.le, H.hk.2.2.le⟩
        ⟨H.hl.1, H.hl.2.1.le, H.hl.2.2.le⟩ (by have := H.hk; have := H.hl; omega)
  let D := (3*(H.A+H.B) - 2*H.q0)^2 + 3*(H.A-H.B)^2 + 3*(H.k-H.l)^2
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hD₁ : D < 12 := q61 q hq r
  have he : ((n : ℤ) - 3)^2 + 3 = 12 * (F.card : ℤ) + D := by
    rw [hnP]
    dsimp only [D, q14.q0]
    linear_combination -6 * hc
  have hf : q2 n = F.card := by
    rw [q2, if_neg hn]
    have he' : (n - 3)^2 + 3 = 12 * F.card + D.toNat := by
      have hcast : ((n-3 : ℕ) : ℤ) = (n : ℤ)-3 := by omega
      rw [← hcast, ← Int.toNat_of_nonneg hD₀] at he
      exact_mod_cast he
    omega
  have hub : BddAbove {m : ℕ | ∃ c : Fin n → ℤ × ℤ, IsClosedChain n c ∧
      Nat.card {p : ℤ × ℤ // IsEnclosed n c p} = m} := by
    refine ⟨q2 n, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact q27 hc
  exact le_csSup hub ⟨H.q18 n, H.q70 hnP, (H.q74 hnP).trans hf.symm⟩

lemma q40 (n : ℕ) : a n = q2 n :=
  le_antisymm (q37 n) (q39 n)

end

end OMA.A257594Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a257594.main := by
  intro n
  rw [OMA.A257594Proof.q40, OMA.A257594Proof.q31]
