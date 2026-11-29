import OMAStatements.S_oeis_a332872
import Mathlib

/-!
Proof idea. Read a word `f : Fin (n+1) → Fin K` as `snoc g v`. It is good iff `g` is good and
every value of `g` is at most `v + 1`. For a surjective good word on `k + 2` values the last letter
is `k + 1` or `k`. Let `c n k` count good surjections onto `k` values and `d n k` count good words
on `k + 2` values whose image misses exactly the value `k`. Then
`c (n+1) (k+2) = c n (k+1) + 2 c n (k+2) + d n k` and `d (n+1) k = c n k + d n k`.
Summing over `k` gives `C (n+1) + 1 = 3 C n + D n` and `D (n+1) = C n + D n`, so
`C (n+3) = 4 C (n+2) - 2 C (n+1)`, which is the recurrence of A007052.
-/

namespace OMA.P332872

open OMA.S_oeis_a332872 Finset

/-- Good surjections onto `k` values. -/
def c (n k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin n → Fin k => Function.Surjective f ∧ Good f)).card

/-- Good words on `k + 2` values whose image misses exactly the value `k`. -/
def d (n k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin n → Fin (k + 2) =>
    univ.image f = univ.erase (Fin.castSucc (Fin.last k)) ∧ Good f)).card

lemma surj_iff {n K : ℕ} (f : Fin n → Fin K) : Function.Surjective f ↔ univ.image f = univ := by
  constructor
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := h y
    simp
  · intro h y
    have : y ∈ univ.image f := by rw [h]; exact mem_univ y
    simpa using this

lemma c_eq (n K : ℕ) :
    c n K = (univ.filter (fun f : Fin n → Fin K => univ.image f = univ ∧ Good f)).card := by
  unfold c
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, surj_iff]

lemma good_snoc {n K : ℕ} (g : Fin n → Fin K) (v : Fin K) :
    Good (Fin.snoc g v : Fin (n + 1) → Fin K) ↔ Good g ∧ ∀ i, (g i).val ≤ v.val + 1 := by
  constructor
  · intro h
    refine ⟨fun x y hxy hyx => ?_, fun i => ?_⟩
    · have h1 := h x.castSucc y.castSucc (by simpa using hxy)
      exact h1 (Fin.castSucc_lt_castSucc_iff.mpr hyx)
    · by_contra hc
      push Not at hc
      have h1 := h (Fin.last n) i.castSucc (by simp; omega)
      exact h1 (Fin.castSucc_lt_last i)
  · rintro ⟨hg, hv⟩ x y hxy hyx
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simp at hxy
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
        have := hv j
        omega
    | cast i =>
      induction y using Fin.lastCases with
      | last => exact absurd hyx (not_lt.mpr (Fin.le_last _))
      | cast j =>
        simp only [Fin.snoc_castSucc] at hxy
        exact hg i j hxy (Fin.castSucc_lt_castSucc_iff.mp hyx)

lemma image_snoc {n K : ℕ} (g : Fin n → Fin K) (v : Fin K) :
    univ.image (Fin.snoc g v : Fin (n + 1) → Fin K) = insert v (univ.image g) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]
  tauto

lemma card_snoc {n K : ℕ} (P : (Fin (n + 1) → Fin K) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      ∑ v : Fin K, (univ.filter (fun g : Fin n → Fin K => P (Fin.snoc g v))).card := by
  have h1 : (univ.filter P).card =
      (univ.filter (fun p : Fin K × (Fin n → Fin K) => P (Fin.snoc p.2 p.1))).card := by
    symm
    apply Finset.card_equiv (Fin.snocEquiv (fun _ => Fin K))
    intro p
    simp [Fin.snocEquiv]
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [card_filter]

lemma insert_eq_iff {K : ℕ} (a : Fin K) (S T : Finset (Fin K)) (ha : a ∈ T) :
    insert a S = T ↔ (S = T ∨ S = T.erase a) := by
  constructor
  · intro h
    by_cases has : a ∈ S
    · left
      rw [← h, insert_eq_of_mem has]
    · right
      ext x
      constructor
      · intro hx
        rw [mem_erase]
        exact ⟨fun hxa => has (hxa ▸ hx), h ▸ mem_insert_of_mem hx⟩
      · intro hx
        rw [mem_erase] at hx
        rw [← h, mem_insert] at hx
        rcases hx.2 with h' | h'
        · exact absurd h' hx.1
        · exact h'
  · rintro (rfl | rfl)
    · exact insert_eq_of_mem ha
    · exact insert_erase ha

lemma good_comp_castSucc {n K : ℕ} (g : Fin n → Fin K) :
    Good (Fin.castSucc ∘ g) ↔ Good g := by
  unfold Good
  simp [Fin.val_castSucc]

/-- Moving a good word to a larger alphabet along `castSucc`. -/
lemma card_lift (n K : ℕ) (S : Finset (Fin K)) :
    (univ.filter (fun g : Fin n → Fin (K + 1) =>
        univ.image g = S.map Fin.castSuccEmb ∧ Good g)).card =
      (univ.filter (fun g : Fin n → Fin K => univ.image g = S ∧ Good g)).card := by
  symm
  apply Finset.card_bij (fun g _ => Fin.castSucc ∘ g)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨?_, (good_comp_castSucc g).mpr hg.2⟩
    rw [← hg.1, map_eq_image, image_image]
    rfl
  · intro a _ b _ h
    funext i
    exact Fin.castSucc_injective _ (congrFun h i)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    have hne : ∀ i, g i ≠ Fin.last K := by
      intro i hi
      have : g i ∈ univ.image g := mem_image_of_mem g (mem_univ i)
      rw [hg.1, hi, mem_map] at this
      obtain ⟨y, -, hy⟩ := this
      exact Fin.castSucc_ne_last y hy
    refine ⟨fun i => (g i).castPred (hne i), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hcomp : Fin.castSucc ∘ (fun i => (g i).castPred (hne i)) = g := by
        funext i; simp
      constructor
      · apply Finset.map_injective Fin.castSuccEmb
        rw [← hg.1, map_eq_image, image_image]
        congr 1
      · rw [← good_comp_castSucc, hcomp]
        exact hg.2
    · funext i
      simp

lemma erase_last_eq (K : ℕ) :
    (univ : Finset (Fin (K + 1))).erase (Fin.last K) = (univ : Finset (Fin K)).map Fin.castSuccEmb := by
  ext x
  simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_castSuccEmb]
  constructor
  · intro hx
    exact ⟨x.castPred hx, by simp⟩
  · rintro ⟨y, rfl⟩
    exact Fin.castSucc_ne_last y

lemma erase_two_eq (k : ℕ) :
    ((univ : Finset (Fin (k + 2))).erase (Fin.castSucc (Fin.last k))).erase (Fin.last (k + 1)) =
      ((univ : Finset (Fin (k + 1))).erase (Fin.last k)).map Fin.castSuccEmb := by
  ext x
  simp only [mem_erase, mem_univ, and_true, mem_map, Fin.coe_castSuccEmb]
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨x.castPred hx1, ?_, by simp⟩
    intro h
    apply hx2
    rw [← Fin.castSucc_castPred x hx1, h]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Fin.castSucc_ne_last y, fun h => hy (Fin.castSucc_injective _ h)⟩

/-- Good words on `K + 1` letters missing exactly the top letter. -/
lemma card_miss_top (n K : ℕ) :
    (univ.filter (fun g : Fin n → Fin (K + 1) =>
        univ.image g = univ.erase (Fin.last K) ∧ Good g)).card = c n K := by
  rw [erase_last_eq, card_lift, c_eq]

lemma rec_c (n k : ℕ) : c (n + 1) (k + 2) = c n (k + 1) + 2 * c n (k + 2) + d n k := by
  rw [c, card_snoc]
  simp only [surj_iff, image_snoc, good_snoc]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h0 : ∀ u : Fin k, (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.castSucc (Fin.castSucc u)) (univ.image g) = univ ∧ Good g ∧
        ∀ i, (g i).val ≤ (Fin.castSucc (Fin.castSucc u)).val + 1)).card = 0 := by
    intro u
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨h1, -, h2⟩
    have hl : Fin.last (k + 1) ∈ insert (Fin.castSucc (Fin.castSucc u)) (univ.image g) := by
      rw [h1]; exact mem_univ _
    rw [mem_insert] at hl
    rcases hl with hl | hl
    · have := congrArg Fin.val hl
      simp at this
      omega
    · obtain ⟨i, -, hi⟩ := mem_image.mp hl
      have := h2 i
      rw [hi] at this
      simp at this
      omega
  rw [Finset.sum_eq_zero (fun u _ => h0 u), zero_add]
  -- the value `k`
  have hk : (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.castSucc (Fin.last k)) (univ.image g) = univ ∧ Good g ∧
        ∀ i, (g i).val ≤ (Fin.castSucc (Fin.last k)).val + 1)).card = c n (k + 2) + d n k := by
    have hb : ∀ g : Fin n → Fin (k + 2), ∀ i, (g i).val ≤ (Fin.castSucc (Fin.last k)).val + 1 := by
      intro g i; have := (g i).isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
    simp only [hb, implies_true, and_true]
    simp only [insert_eq_iff _ _ _ (mem_univ _), or_and_right]
    rw [filter_or, card_union_of_disjoint, ← c_eq]
    · rfl
    · rw [disjoint_filter]
      rintro g - ⟨h1, -⟩ ⟨h2, -⟩
      rw [h1] at h2
      have : Fin.castSucc (Fin.last k) ∈ (univ : Finset (Fin (k + 2))).erase
          (Fin.castSucc (Fin.last k)) := by rw [← h2]; exact mem_univ _
      simp at this
  -- the value `k + 1`
  have hl : (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.last (k + 1)) (univ.image g) = univ ∧ Good g ∧
        ∀ i, (g i).val ≤ (Fin.last (k + 1)).val + 1)).card = c n (k + 2) + c n (k + 1) := by
    have hb : ∀ g : Fin n → Fin (k + 2), ∀ i, (g i).val ≤ (Fin.last (k + 1)).val + 1 := by
      intro g i; have := (g i).isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
    simp only [hb, implies_true, and_true]
    simp only [insert_eq_iff _ _ _ (mem_univ _), or_and_right]
    rw [filter_or, card_union_of_disjoint, ← c_eq, card_miss_top]
    · rw [disjoint_filter]
      rintro g - ⟨h1, -⟩ ⟨h2, -⟩
      rw [h1] at h2
      have : Fin.last (k + 1) ∈ (univ : Finset (Fin (k + 2))).erase (Fin.last (k + 1)) := by
        rw [← h2]; exact mem_univ _
      simp at this
  rw [hk, hl]
  ring

lemma rec_d (n k : ℕ) : d (n + 1) k = c n k + d n k := by
  rw [d, card_snoc]
  simp only [image_snoc, good_snoc]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hE : Fin.last (k + 1) ∈ (univ : Finset (Fin (k + 2))).erase (Fin.castSucc (Fin.last k)) := by
    simp [Fin.ext_iff]
  have h0 : ∀ u : Fin k, (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.castSucc (Fin.castSucc u)) (univ.image g) =
        univ.erase (Fin.castSucc (Fin.last k)) ∧ Good g ∧
        ∀ i, (g i).val ≤ (Fin.castSucc (Fin.castSucc u)).val + 1)).card = 0 := by
    intro u
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨h1, -, h2⟩
    rw [← h1, mem_insert] at hE
    rcases hE with hl | hl
    · have := congrArg Fin.val hl
      simp at this
      omega
    · obtain ⟨i, -, hi⟩ := mem_image.mp hl
      have := h2 i
      rw [hi] at this
      simp at this
      omega
  rw [Finset.sum_eq_zero (fun u _ => h0 u), zero_add]
  have hk : (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.castSucc (Fin.last k)) (univ.image g) =
        univ.erase (Fin.castSucc (Fin.last k)) ∧ Good g ∧
        ∀ i, (g i).val ≤ (Fin.castSucc (Fin.last k)).val + 1)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨h1, -, -⟩
    have : Fin.castSucc (Fin.last k) ∈ (univ : Finset (Fin (k + 2))).erase
        (Fin.castSucc (Fin.last k)) := by rw [← h1]; exact mem_insert_self _ _
    simp at this
  have hl : (univ.filter (fun g : Fin n → Fin (k + 2) =>
      insert (Fin.last (k + 1)) (univ.image g) = univ.erase (Fin.castSucc (Fin.last k)) ∧
        Good g ∧ ∀ i, (g i).val ≤ (Fin.last (k + 1)).val + 1)).card = c n k + d n k := by
    have hb : ∀ g : Fin n → Fin (k + 2), ∀ i, (g i).val ≤ (Fin.last (k + 1)).val + 1 := by
      intro g i; have := (g i).isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
    simp only [hb, implies_true, and_true]
    simp only [insert_eq_iff _ _ _ hE, or_and_right]
    rw [filter_or, card_union_of_disjoint, erase_two_eq, card_lift, card_miss_top]
    · rw [add_comm]; rfl
    · rw [disjoint_filter]
      rintro g - ⟨h1, -⟩ ⟨h2, -⟩
      rw [h1] at h2
      have : Fin.last (k + 1) ∈ ((univ : Finset (Fin (k + 2))).erase
          (Fin.castSucc (Fin.last k))).erase (Fin.last (k + 1)) := by rw [← h2]; exact hE
      simp at this
  rw [hk, hl, zero_add]

lemma c_zero_right (n : ℕ) (hn : 1 ≤ n) : c n 0 = 0 := by
  rw [c, card_eq_zero, filter_eq_empty_iff]
  intro f _
  exact Fin.elim0 (f ⟨0, by omega⟩)

lemma c_one_right (n : ℕ) (hn : 1 ≤ n) : c n 1 = 1 := by
  rw [c, card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext i; exact Subsingleton.elim _ _
  · rintro rfl
    refine ⟨fun y => ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩, ?_⟩
    intro x y h; simp at h

lemma c_vanish (n k : ℕ) (h : n < k) : c n k = 0 := by
  rw [c, card_eq_zero, filter_eq_empty_iff]
  rintro f - ⟨hf, -⟩
  have := Fintype.card_le_of_surjective f hf
  simp at this
  omega

lemma d_vanish (n k : ℕ) (h : n < k + 1) : d n k = 0 := by
  rw [d, card_eq_zero, filter_eq_empty_iff]
  rintro f - ⟨hf, -⟩
  have h1 := card_image_le (s := (univ : Finset (Fin n))) (f := f)
  rw [hf, card_erase_of_mem (mem_univ _)] at h1
  simp at h1
  omega

lemma c_zero_zero : c 0 0 = 1 := by
  rw [c]
  decide

lemma a_eq (n : ℕ) : a n = ∑ k ∈ range (n + 1), c n k := rfl

/-- The sum of the `d n k`. -/
def D (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), d n k

lemma sum_ext (f : ℕ → ℕ) (m j : ℕ) (h : ∀ i, m ≤ i → f i = 0) :
    ∑ k ∈ range (m + j), f k = ∑ k ∈ range m, f k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, sum_range_succ, ih, h _ (by omega), add_zero]

lemma S1 (n : ℕ) (hn : 1 ≤ n) : a (n + 1) + 1 = 3 * a n + D n := by
  have e1 : a (n + 1) = ∑ k ∈ range n, c (n + 1) (k + 2) + c (n + 1) 1 + c (n + 1) 0 := by
    rw [a_eq, sum_range_succ', sum_range_succ']
  have e2 : a n = ∑ k ∈ range n, c n (k + 1) + c n 0 := by
    rw [a_eq, sum_range_succ']
  have e3 : a n = ∑ k ∈ range n, c n (k + 2) + c n 1 + c n 0 := by
    rw [a_eq, ← sum_ext (c n) (n + 1) 1 (fun i hi => c_vanish n i (by omega)),
      show n + 1 + 1 = n + 2 by omega, sum_range_succ', sum_range_succ']
  have e4 : D n = ∑ k ∈ range n, d n k := by
    rw [D, sum_range_succ, d_vanish n n (by omega), add_zero]
  have e5 : ∑ k ∈ range n, c (n + 1) (k + 2) =
      ∑ k ∈ range n, c n (k + 1) + 2 * ∑ k ∈ range n, c n (k + 2) + ∑ k ∈ range n, d n k := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => rec_c n k
  rw [c_one_right (n + 1) (by omega), c_zero_right (n + 1) (by omega)] at e1
  rw [c_zero_right n hn] at e2 e3
  rw [c_one_right n hn] at e3
  omega

lemma S2 (n : ℕ) : D (n + 1) = a n + D n := by
  rw [D, sum_congr rfl fun k _ => rec_d n k, sum_add_distrib]
  rw [a_eq, ← sum_ext (c n) (n + 1) 1 (fun i hi => c_vanish n i (by omega))]
  rw [sum_range_succ (fun k => d n k), d_vanish n (n + 1) (by omega), add_zero, D]

lemma a_one : a 1 = 1 := by
  rw [a_eq, sum_range_succ, sum_range_succ, sum_range_zero, c_zero_right 1 le_rfl,
    c_one_right 1 le_rfl]

lemma D_one : D 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, S2]
  rw [a_eq, D, sum_range_succ, sum_range_succ, sum_range_zero, sum_range_zero, c_zero_zero,
    d_vanish 0 0 (by omega)]
  norm_num

end OMA.P332872

open OMA.S_oeis_a332872 OMA.P332872 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332872.main := by
  have key : ∀ n : ℕ, ((a (n + 1) : ℕ) : ℤ) = A007052 n ∧ ((a (n + 2) : ℕ) : ℤ) = A007052 (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h2 := S1 1 le_rfl
      rw [a_one, D_one] at h2
      norm_num at h2
      refine ⟨?_, ?_⟩
      · rw [a_one]; rfl
      · have : a 2 = 3 := by omega
        rw [this]; rfl
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have s1 := S1 (n + 2) (by omega)
      have s2 := S2 (n + 1)
      have s3 := S1 (n + 1) (by omega)
      have hA : A007052 (n + 1 + 1) = 4 * A007052 (n + 1) - 2 * A007052 n := rfl
      rw [hA, ← h1, ← h2]
      have : ((a (n + 1 + 2) : ℕ) : ℤ) = 4 * (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) := by
        have e1 : ((a (n + 2 + 1) : ℕ) : ℤ) + 1 = 3 * (a (n + 2) : ℤ) + (D (n + 2) : ℤ) := by
          exact_mod_cast s1
        have e2 : ((D (n + 1 + 1) : ℕ) : ℤ) = (a (n + 1) : ℤ) + (D (n + 1) : ℤ) := by
          exact_mod_cast s2
        have e3 : ((a (n + 1 + 1) : ℕ) : ℤ) + 1 = 3 * (a (n + 1) : ℤ) + (D (n + 1) : ℤ) := by
          exact_mod_cast s3
        simp only [show n + 2 + 1 = n + 1 + 2 by omega, show n + 1 + 1 = n + 2 by omega] at e1 e2 e3
        linarith
      exact this
  intro n
  exact (key n).1
