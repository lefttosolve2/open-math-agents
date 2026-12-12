import FormalConjectures.ErdosProblems.«876»

/-! `2.064 < maxRecipSum < 4` for infinite sum-free sets:
upper bound `3.99 < 4` via dyadic level-set counting, layer-cake comparison, and
a finite decision-tree prefix certificate on `[1, 16]`;
lower bound `2.064 < s` via Abbott's bitmask-verified prefix + doubling tail `T · 2^i`. -/

namespace E876

open Finset Erdos876
open scoped Classical

noncomputable def F (A : Set ℕ) (n : ℕ) := (Icc 1 n).filter (· ∈ A)
noncomputable abbrev C (A : Set ℕ) (n : ℕ) := (F A n).card
lemma memF {A : Set ℕ} {n i : ℕ} : i ∈ F A n ↔ (1 ≤ i ∧ i ≤ n) ∧ i ∈ A := by simp [F]

lemma no_sum {A : Set ℕ} (hf : IsSubsetSumFree A) {T : Finset ℕ} {a : ℕ} (ha : a ∈ A)
    (hTA : (T : Set ℕ) ⊆ A) (hc : 2 ≤ T.card) (he : ∑ t ∈ T, t = a) : False := by
  refine (hf a ha).2 ⟨T, fun x hx => ⟨hTA hx, ?_⟩, he.symm⟩
  have hpos := sum_pos (fun i hi => (hf i (hTA (mem_of_mem_erase hi))).1)
    (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  have := sum_erase_add T (fun i : ℕ => i) hx
  change x < a; omega

lemma counting (A : Set ℕ) (hf : IsSubsetSumFree A) (n y : ℕ) :
    (C A y + 1) * C A n ≤ n + (C A y + 1) * y := by
  let S := F A y; let D := F A n; let K := S ∪ {0}; let P (s : ℕ) := S.filter (· ≤ s)
  have hK : K.card = S.card + 1 := by simp [K, S, F]
  have hps (s : ℕ) : P s ⊆ S := filter_subset _ _
  have strict {s t : ℕ} (hst : s < t) (ht : t ∈ K) : t ∈ P t \ P s := by
    have htn : t ≠ 0 := by omega
    simp [P, show t ∈ S by simpa [K, htn] using ht, hst.not_ge]
  have neq (s t q r : ℕ) (hlt : s < t) (ht : t ∈ K) (hq : q ∈ D \ P s) (hr : r ∈ D \ P t) :
      (∑ i ∈ P s, i) + q ≠ (∑ i ∈ P t, i) + r := fun he => by
    let B := P t \ P s
    have hsum := sum_sdiff (f := fun i : ℕ => i)
      (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hlt.le⟩ : P s ⊆ P t)
    have hrB : r ∉ B := fun h => (mem_sdiff.mp hr).2 (mem_sdiff.mp h).1
    refine no_sum hf (T := insert r B) ((memF.mp (mem_sdiff.mp hq).1).2) ?_ ?_ ?_
    · intro i hi; rcases mem_insert.mp hi with rfl | hi
      · exact (memF.mp (mem_sdiff.mp hr).1).2
      · exact (memF.mp (hps t (mem_sdiff.mp hi).1)).2
    · rw [card_insert_of_notMem hrB]
      have := card_pos.mpr (show B.Nonempty from ⟨t, strict hlt ht⟩); omega
    · rw [sum_insert hrB]; change (∑ i ∈ B, i) + (∑ i ∈ P s, i) = ∑ i ∈ P t, i at hsum; omega
  have upper' : (K.sigma fun s => D \ P s).card ≤ (Icc 1 (n + ∑ i ∈ S, i)).card := by
    refine card_le_card_of_injOn (fun v : (_ : ℕ) × ℕ => (∑ i ∈ P v.1, i) + v.2) ?_ ?_
    · rintro ⟨s, q⟩ h
      have hq := memF.mp (mem_sdiff.mp (mem_sigma.mp h).2).1
      change (1 ≤ q ∧ q ≤ n) ∧ q ∈ A at hq
      have := sum_le_sum_of_subset_of_nonneg (hps s) (f := fun i : ℕ => i) fun _ _ _ => Nat.zero_le _
      exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨s, q⟩ hv ⟨t, r⟩ hw he
      obtain ⟨hs, hq⟩ := mem_sigma.mp hv; obtain ⟨ht, hr⟩ := mem_sigma.mp hw
      change (∑ i ∈ P s, i) + q = (∑ i ∈ P t, i) + r at he
      rcases lt_trichotomy s t with hh | rfl | hh
      · exact (neq s t q r hh ht hq hr he).elim
      · have : q = r := Nat.add_left_cancel he; subst r; rfl
      · exact (neq t s r q hh hs hr hq he.symm).elim
  simp only [Nat.card_Icc, Nat.add_sub_cancel, card_sigma] at upper'
  have hn := sum_le_sum (s := K) fun s _ =>
    (card_le_card (show D ⊆ (D \ P s) ∪ P s by intro x hx; by_cases h : x ∈ P s <;> simp [hx, h])).trans
      (card_union_le _ _)
  rw [sum_const, nsmul_eq_mul, hK, sum_add_distrib] at hn
  have countsum : ∑ s ∈ K, (P s).card = ∑ a ∈ S, (K.filter (a ≤ ·)).card := by simp only [P, card_filter]; rw [sum_comm]
  have hsums := sum_le_sum fun a (ha : a ∈ S) => by
    have ha' := memF.mp ha
    have := card_le_card (show K.filter (a ≤ ·) ⊆ Icc a y from fun s hs => by
      obtain ⟨hsk, has⟩ := mem_filter.mp hs; have hsn : s ≠ 0 := by omega
      exact mem_Icc.mpr ⟨has, (memF.mp (by simpa [K, hsn] using hsk : s ∈ S)).1.2⟩)
    rw [Nat.card_Icc] at this; exact (show (K.filter (a ≤ ·)).card + a ≤ y + 1 by omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← countsum] at hsums
  have hsy : S.card ≤ y := by simpa [S, F] using card_le_card (filter_subset (· ∈ A) (Icc 1 y))
  change (S.card + 1) * D.card ≤ n + (S.card + 1) * y
  nlinarith only [upper', hn, hsums, hsy]

lemma compareSum {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (S : Finset ι) (T : Finset κ)
    (hb : ∀ i ∈ T, 0 ≤ b i)
    (h : ∀ t : ℝ, 0 < t → (S.filter (t ≤ a ·)).card ≤ (T.filter (t ≤ b ·)).card) :
    ∑ i ∈ S, a i ≤ ∑ j ∈ T, b j := by
  induction S using strongInduction generalizing T with
  | H S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x, hx, hmax⟩ := exists_max_image S a hn
      by_cases hp : 0 < a x
      · obtain ⟨y, hy⟩ := card_pos.mp
          ((card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩ : 0 < (S.filter (a x ≤ a ·)).card).trans_le (h _ hp))
        obtain ⟨hyT, hxy⟩ := mem_filter.mp hy
        have key := ih _ (erase_ssubset hx) (T.erase y) (fun j hj => hb j (mem_of_mem_erase hj)) fun t ht => by
          by_cases htx : t ≤ a x
          · simp only [filter_erase]
            rw [card_erase_of_mem (mem_filter.mpr ⟨hx, htx⟩), card_erase_of_mem (mem_filter.mpr ⟨hyT, htx.trans hxy⟩)]
            exact Nat.sub_le_sub_right (h t ht) 1
          · rw [filter_eq_empty_iff.mpr fun i hi hti => htx (hti.trans (hmax i (mem_of_mem_erase hi))), card_empty]
            exact Nat.zero_le _
        rw [← sum_erase_add S a hx, ← sum_erase_add T b hyT]; exact add_le_add key hxy
      · exact (sum_nonpos fun i hi => (hmax i hi).trans (le_of_not_gt hp)).trans (sum_nonneg hb)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, sum_empty]; exact sum_nonneg hb

lemma compareTwo (a b c : ℕ → ℝ) (N : ℕ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ t : ℝ, 0 < t → ((range N).filter (t ≤ a ·)).card ≤
      ((range N).filter (t ≤ b ·)).card + ((range N).filter (t ≤ c ·)).card) :
    ∑ i ∈ range N, a i ≤ (∑ i ∈ range N, b i) + ∑ i ∈ range N, c i := by
  let S := range N; let f := Sum.elim b c
  simpa [f, S, sum_disjSum] using compareSum a f S (S.disjSum S) (by rintro (i | j) _; exacts [hb i, hc j])
    fun t ht => by
      have eq : (S.disjSum S).filter (t ≤ f ·) = (S.filter (t ≤ b ·)).disjSum (S.filter (t ≤ c ·)) := by
        ext (i | j) <;> simp [f]
      rw [eq, card_disjSum]; exact h t ht

noncomputable def z (n : ℕ) : ℝ := 1 / (n : ℝ) - 1 / (n + 1 : ℝ)
noncomputable def piece (A : Set ℕ) (l u : ℕ) : ℝ := ∑ n ∈ Ioc l u, (C A n : ℝ) * z n
def L (e : ℕ) := 16 * 2 ^ e
noncomputable def beta (A : Set ℕ) (e : ℕ) := piece A (L e) (2 * L e)
lemma Lpos (e : ℕ) : 0 < L e := by dsimp [L]; positivity
lemma z_eq {n : ℕ} (hn : 0 < n) : z n = 1 / ((n : ℝ) * (n + 1)) := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  dsimp [z]; field_simp; ring
lemma zpos {n : ℕ} (hn : 0 < n) : 0 ≤ z n := by rw [z_eq hn]; positivity
lemma nz {n : ℕ} (hn : 0 < n) : (n : ℝ) * z n = 1 / (n + 1 : ℝ) := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [z_eq hn]; field_simp
lemma zblock (l : ℕ) (hp : 0 < l) : ∑ n ∈ Ioc l (2 * l), z n ≤ 1 / (2 * (l : ℝ)) := by
  have tel (u : ℕ) (h : l ≤ u) : ∑ n ∈ Ioc l u, z n = 1 / ((l : ℝ) + 1) - 1 / ((u : ℝ) + 1) := by
    induction u, h using Nat.le_induction with
    | base => simp
    | succ u hu ih => rw [sum_Ioc_succ_top hu, ih]; dsimp [z]; push_cast; ring
  rw [tel _ (by omega)]; push_cast; have hl : (0 : ℝ) < l := by exact_mod_cast hp
  field_simp; nlinarith

lemma harmonic (e : ℕ) : ∑ n ∈ Ioc (L e) (2 * L e), 1 / ((n : ℝ) + 1) ≤ 5 / 6 := by
  let m := 8 * 2 ^ e; have hm : 0 < m := by dsimp [m]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show L e = 2 * m by dsimp [L, m]; ring, show 2 * (2 * m) = 4 * m by ring,
    ← sum_Ioc_consecutive (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) (show 2 * m ≤ 3 * m by omega) (show 3 * m ≤ 4 * m by omega)]
  have part (k : ℕ) (hk : 0 < k) : ∑ n ∈ Ioc (k * m) ((k + 1) * m), 1 / ((n : ℝ) + 1) ≤ 1 / (k : ℝ) := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    calc _ ≤ ∑ _n ∈ Ioc (k * m) ((k + 1) * m), 1 / ((k : ℝ) * m) := sum_le_sum fun n hn =>
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast ((mem_Ioc.mp hn).1.trans (Nat.lt_succ_self n)).le)
      _ = _ := by simp [Nat.add_mul]; field_simp
  linarith only [part 2 (by decide), part 3 (by decide)]

lemma beta_count (A : Set ℕ) (e : ℕ) : beta A e ≤ (C A (2 * L e) : ℝ) / (2 * L e) := by
  unfold beta piece
  calc _ ≤ ∑ n ∈ Ioc (L e) (2 * L e), (C A (2 * L e) : ℝ) * z n := sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card fun _ hx =>
          memF.mpr ⟨⟨(memF.mp hx).1.1, (memF.mp hx).1.2.trans (mem_Ioc.mp hn).2⟩, (memF.mp hx).2⟩))
          (zpos (by have := (mem_Ioc.mp hn).1; omega))
    _ ≤ _ := by rw [← mul_sum, div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left (zblock _ (Lpos e)) (Nat.cast_nonneg _)

lemma beta_bound (A : Set ℕ) (hf : IsSubsetSumFree A) (e y : ℕ) :
    beta A e ≤ (5 / 6) / ((C A y : ℝ) + 1) + (y : ℝ) / (2 * L e) := by
  let K : ℝ := (C A y : ℝ) + 1; have hK : 0 < K := by dsimp [K]; positivity
  have pt (n : ℕ) (hn : 0 < n) : (C A n : ℝ) * z n ≤ (1 / ((n : ℝ) + 1)) / K + y * z n := by
    have h' : K * (C A n : ℝ) ≤ n + K * y := by dsimp [K]; exact_mod_cast counting A hf n y
    have hv : (C A n : ℝ) ≤ n / K + y := by rw [← sub_le_iff_le_add, le_div_iff₀ hK]; nlinarith only [h']
    have hh := mul_le_mul_of_nonneg_right hv (zpos hn)
    rw [← nz hn]; linarith only [hh, show ((n : ℝ) / K + y) * z n = (n * z n) / K + y * z n by ring]
  unfold beta piece
  calc _ ≤ ∑ n ∈ Ioc (L e) (2 * L e), ((1 / ((n : ℝ) + 1)) / K + (y : ℝ) * z n) :=
        sum_le_sum fun n hn => pt n (by have := (mem_Ioc.mp hn).1; omega)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum, div_eq_mul_one_div (y : ℝ)]
      exact add_le_add (div_le_div_of_nonneg_right (harmonic e) hK.le)
        (mul_le_mul_of_nonneg_left (zblock _ (Lpos e)) (Nat.cast_nonneg _))

lemma abel (A : Set ℕ) (N : ℕ) : (∑ v ∈ F A N, 1 / (v : ℝ)) = piece A 0 N + (C A N : ℝ) / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [C, F, piece]
  | succ n ih =>
    have he : F A (n + 1) = if n + 1 ∈ A then insert (n + 1) (F A n) else F A n := by
      ext x; by_cases hx : x = n + 1 <;> split_ifs <;> simp_all [memF] <;> omega
    have hnot : n + 1 ∉ F A n := fun h => (Nat.not_succ_le_self n) (memF.mp h).1.2
    rw [show piece A 0 (n + 1) = piece A 0 n + (C A (n + 1) : ℝ) * z (n + 1) from sum_Ioc_succ_top (Nat.zero_le n) _]
    change _ = _ + ((F A (n + 1)).card : ℝ) / _; unfold C at *; rw [he]
    split <;> (simp only [card_insert_of_notMem hnot, sum_insert hnot, z, Nat.cast_succ]; rw [ih]; ring)

lemma join_blocks (A : Set ℕ) (N : ℕ) : piece A 0 (L N) = piece A 0 16 + ∑ e ∈ range N, beta A e := by
  induction N with
  | zero => simp [L]
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, show L (N + 1) = 2 * L N by dsimp [L]; ring]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (show L N ≤ 2 * L N by omega)).symm

inductive Certificate where
  | bound (y h : ℕ)
  | bad (p q : ℕ)
  | split (i : ℕ) (no yes : Certificate)

def verify : Certificate → Finset ℕ → Finset ℕ → Bool
  | .bound y h, lo, hi => decide ((∑ v ∈ hi, ((1 : ℚ) / v - 1 / 17)) +
      h * ((5 / 6 : ℚ) / (((lo.filter (· ≤ y)).card : ℚ) + 1)) + 4 / (2 : ℚ) ^ h + y / 16 ≤ 31 / 10)
  | .bad p q, lo, _ => decide (p ≠ q ∧ p ∈ lo ∧ q ∈ lo ∧ p + q ∈ lo)
  | .split i no yes, lo, hi => verify no lo (hi.erase i) && verify yes (insert i lo) hi

private def certificate : Certificate := (.split 1 (.split 2 (.split 3 (.split 4 (.split 5 (.split 6 (.bound 0 2) (.bound 6 2)) (.bound 5 2)) (.bound 4 2)) (.bound 3 2)) (.split 3 (.bound 2 3) (.bound 3 3))) (.split 2 (.split 3 (.split 4 (.split 5 (.split 6 (.bound 1 3) (.bound 6 3)) (.split 6 (.bound 5 3) (.bad 1 5))) (.split 5 (.split 6 (.bound 4 3) (.bound 6 3)) (.bad 1 4))) (.split 4 (.split 5 (.split 6 (.bound 3 3) (.split 7 (.bound 6 3) (.bad 1 6))) (.split 6 (.bound 5 4) (.bad 1 5))) (.bad 1 3))) (.split 3 (.split 4 (.split 5 (.split 6 (.split 7 (.bound 2 3) (.split 8 (.split 9 (.bound 2 3) (.bad 2 7)) (.bad 1 7))) (.split 7 (.split 8 (.split 9 (.bound 2 3) (.split 10 (.bound 2 3) (.bad 1 9))) (.bad 2 6)) (.bad 1 6))) (.split 6 (.split 7 (.split 8 (.split 9 (.bound 5 4) (.split 10 (.bound 5 4) (.bad 1 9))) (.split 9 (.split 10 (.bound 5 4) (.bad 2 8)) (.bad 1 8))) (.bad 2 5)) (.bad 1 5))) (.split 5 (.split 6 (.split 7 (.split 8 (.bound 4 4) (.split 9 (.split 10 (.bound 4 4) (.bad 2 8)) (.bad 1 8))) (.split 8 (.split 9 (.split 10 (.bound 4 4) (.split 11 (.bound 4 4) (.bad 1 10))) (.bad 2 7)) (.bad 1 7))) (.bad 2 4)) (.bad 1 4))) (.bad 1 2))))

lemma prefix_bound (A : Set ℕ) (hf : IsSubsetSumFree A) :
    ∃ y h : ℕ, (∑ v ∈ F A 16, ((1 : ℝ) / v - 1 / 17)) +
      h * ((5 / 6 : ℝ) / ((C A y : ℝ) + 1)) + 4 / (2 : ℝ) ^ h + y / 16 ≤ 31 / 10 := by
  let S := F A 16
  have sound (c : Certificate) (lo hi : Finset ℕ) (hl : lo ⊆ S) (hu : S ⊆ hi) (hcap : hi ⊆ Icc 1 16)
      (hc : verify c lo hi = true) :
      ∃ y h : ℕ, (∑ v ∈ S, ((1 : ℝ) / v - 1 / 17)) + h * ((5 / 6 : ℝ) / ((C A y : ℝ) + 1)) + 4 / (2 : ℝ) ^ h + y / 16 ≤ 31 / 10 := by
    induction c generalizing lo hi with
    | split i no yes ih0 ih1 =>
      change (_ && _) = true at hc; simp only [Bool.and_eq_true] at hc
      by_cases hz : i ∈ S
      · exact ih1 _ _ (insert_subset hz hl) hu hcap hc.2
      · exact ih0 _ _ hl (fun v hv => mem_erase.mpr ⟨fun (e : v = i) => hz (e ▸ hv), hu hv⟩)
          ((erase_subset ..).trans hcap) hc.1
    | bad p q =>
      obtain ⟨hpq, hp, hq, hs⟩ : p ≠ q ∧ p ∈ lo ∧ q ∈ lo ∧ p + q ∈ lo := of_decide_eq_true hc
      have pA := (memF.mp (hl hp)).2; have qA := (memF.mp (hl hq)).2; have sA := (memF.mp (hl hs)).2
      exact (no_sum hf (T := {p, q}) sA (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
        (by simp [hpq]) (by simp [hpq])).elim
    | bound y h =>
      let k := (lo.filter (· ≤ y)).card
      have hh' : (∑ v ∈ hi, ((1 : ℝ) / v - 1 / 17)) + h * ((5 / 6 : ℝ) / ((k : ℝ) + 1)) + 4 / (2 : ℝ) ^ h + y / 16 ≤ 31 / 10 := by
        have lift := Rat.cast_le (K := ℝ).mpr (of_decide_eq_true hc); push_cast at lift; exact lift
      have hk : k ≤ C A y := card_le_card fun v hv => by
        obtain ⟨hv, hy⟩ := mem_filter.mp hv; have hh := memF.mp (hl hv); exact memF.mpr ⟨⟨hh.1.1, hy⟩, hh.2⟩
      have hf' := sum_le_sum_of_subset_of_nonneg (f := fun v : ℕ => (1 : ℝ) / v - 1 / 17) hu fun i hi _ =>
        sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (mem_Icc.mp (hcap hi)).1)
          (by exact_mod_cast show i ≤ 17 by have := (mem_Icc.mp (hcap hi)).2; omega))
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5 / 6) (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hk 1 : (k : ℝ) + 1 ≤ (C A y : ℝ) + 1)
      exact ⟨y, h, by linarith only [hh', hf', mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg h)]⟩
  exact sound certificate ∅ (Icc 1 16) (empty_subset _) (filter_subset _ _) Subset.rfl (by decide +kernel)

noncomputable def reserve (e : ℕ) : ℝ := (if e % 2 = 0 then 7 / 8 else 5 / 8) / (2 : ℝ) ^ (e / 2)
noncomputable def early (e : ℕ) := reserve e - reserve (e + 1)
lemma early_spec (e : ℕ) : 0 ≤ early e ∧ 2 ≤ (2 * (L e : ℝ)) * (early e) ^ 2 := by
  let j := e / 2; have hj : 0 < (2 : ℝ) ^ j := by positivity
  rcases show e = 2 * j ∨ e = 2 * j + 1 by dsimp [j]; omega with he | he <;>
    rw [he] <;> simp [early, reserve, L, pow_add, pow_mul, show (2 * j + 1) / 2 = j by omega,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1 + 1) % 2 = 0 by omega] <;>
    rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num] <;>
    constructor <;> field_simp <;> nlinarith [sq_pos_of_pos hj]

lemma geom (N : ℕ) : ∑ e ∈ range N, 1 / (2 : ℝ) ^ e = 2 - 2 / (2 : ℝ) ^ N := by
  induction N with | zero => norm_num | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma high_gap (A : Set ℕ) (hf : IsSubsetSumFree A) {r s : ℕ} (hrs : r ≤ s) {t : ℝ}
    (ht : 0 < t) (he : early r < t) (hr : t ≤ beta A r) (hs : t ≤ beta A s) : t ≤ 2 / (2 : ℝ) ^ (s - r) := by
  let d := 2 * L r; have hd : 0 < (d : ℝ) := by dsimp [d, L]; positivity
  have hcr' : t * (d : ℝ) ≤ C A d := (le_div_iff₀ hd).mp (by simpa [d] using hr.trans (beta_count A r))
  have hdr : 2 ≤ (d : ℝ) * t ^ 2 :=
    (by simpa [d] using (early_spec r).2 : 2 ≤ (d : ℝ) * (early r) ^ 2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (early_spec r).1 he.le 2) hd.le)
  have hfirst : (5 / 6 : ℝ) / ((C A d : ℝ) + 1) ≤ t / 2 := (div_le_iff₀ (by positivity)).mpr <| by
    nlinarith only [mul_le_mul_of_nonneg_left hcr' ht.le, hdr, ht]
  have hsec : (d : ℝ) / (2 * (L s : ℝ)) = 1 / (2 : ℝ) ^ (s - r) := by
    have hp : (2 : ℝ) ^ s = 2 ^ r * 2 ^ (s - r) := by conv_lhs => rw [show s = r + (s - r) by omega, pow_add]
    dsimp [d, L]; push_cast; rw [hp]; field_simp
  have h := hs.trans (beta_bound A hf s d); rw [hsec] at h; rw [div_eq_mul_one_div 2]; linarith only [h, hfirst]

lemma tail (A : Set ℕ) (hf : IsSubsetSumFree A) (N y h : ℕ) :
    ∑ e ∈ range N, beta A e ≤ (7 / 8 : ℝ) + h * ((5 / 6) / ((C A y : ℝ) + 1)) + 4 / (2 : ℝ) ^ h + y / 16 := by
  let U : ℝ := (5 / 6) / ((C A y : ℝ) + 1); have hU : 0 ≤ U := by dsimp [U]; positivity
  let b (i : ℕ) := min U (beta A i); let c (i : ℕ) := min U (2 / (2 : ℝ) ^ i)
  have hh := compareTwo b early c N (fun i => (early_spec i).1) (fun i => le_min hU (by positivity)) fun t ht => by
    let S := (range N).filter (t ≤ b ·); let E := (range N).filter (t ≤ early ·); let G := S \ E
    refine ((card_le_card (show S ⊆ E ∪ G by intro i hi; by_cases h : i ∈ E <;> simp [G, hi, h])).trans
      (card_union_le ..)).trans (Nat.add_le_add_left ?_ _)
    by_cases hn : G.Nonempty
    · let r := G.min' hn; let s := G.max' hn
      have hv {i} (hi : i ∈ G) : i < N ∧ early i < t ∧ t ≤ U ∧ t ≤ beta A i := by
        obtain ⟨hiS, hiE⟩ := mem_sdiff.mp hi; obtain ⟨hir, hb⟩ := mem_filter.mp hiS
        exact ⟨mem_range.mp hir, lt_of_not_ge fun h => hiE (mem_filter.mpr ⟨hir, h⟩), (le_min_iff.mp hb).1, (le_min_iff.mp hb).2⟩
      have hr := hv (G.min'_mem hn); have hs := hv (G.max'_mem hn)
      have hgap := high_gap A hf (G.min'_le s (G.max'_mem hn)) ht hr.2.1 hr.2.2.2 hs.2.2.2
      have hcnum : G.card ≤ s + 1 - r := by
        simpa using card_le_card (show G ⊆ Icc r s from fun i hi => mem_Icc.mpr ⟨G.min'_le i hi, G.le_max' i hi⟩)
      have sub : range G.card ⊆ (range N).filter (t ≤ c ·) := fun i hi => by
        have hi' := mem_range.mp hi; have hN := hs.1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),
          le_min hr.2.2.1 (hgap.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))))⟩
      simpa using card_le_card sub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hh' := sum_le_sum (s := range N) fun e _ => by
    show beta A e ≤ b e + (y : ℝ) / (2 * L e)
    dsimp [b]; rw [← min_add_add_right]; exact le_min (beta_bound A hf e y) (le_add_of_nonneg_right (by positivity))
  rw [sum_add_distrib] at hh'
  have hy : (∑ e ∈ range N, (y : ℝ) / (2 * L e)) ≤ y / 16 := by
    have eq (i : ℕ) : (y : ℝ) / (2 * L i) = ((y : ℝ) / 32) * (1 / (2 : ℝ) ^ i) := by dsimp [L]; push_cast; ring
    simp_rw [eq]; rw [← mul_sum, geom]
    linarith [mul_le_mul_of_nonneg_left (sub_le_self (2 : ℝ) (by positivity : 0 ≤ 2 / (2 : ℝ) ^ N)) (by positivity : 0 ≤ (y : ℝ) / 32)]
  have hearly : ∑ e ∈ range N, early e ≤ 7 / 8 := by
    have hsum : ∀ M, (∑ e ∈ range M, early e) + reserve M = reserve 0 := fun M => by
      induction M with | zero => simp | succ n ih => rw [sum_range_succ, show early n = reserve n - reserve (n + 1) from rfl]; linarith
    have hp : 0 ≤ reserve N := by dsimp [reserve]; split <;> positivity
    rw [show reserve 0 = 7 / 8 by norm_num [reserve]] at hsum; linarith [hsum N]
  have hx : ∑ e ∈ range N, c e ≤ h * U + 4 / (2 : ℝ) ^ h := by
    by_cases hN : N ≤ h
    · exact ((sum_le_sum (s := range N) fun _ _ => min_le_left U _).trans
        (by simp only [sum_const, card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hU)).trans
        (le_add_of_nonneg_right (by positivity))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : h ≤ N)
    rw [hk, sum_range_add]
    refine add_le_add (by simpa using sum_le_sum (s := range h) fun e _ => min_le_left U (2 / (2 : ℝ) ^ e)) ?_
    refine (sum_le_sum (s := range k) fun e _ => min_le_right U (2 / (2 : ℝ) ^ (h + e))).trans ?_
    simp only [pow_add, div_mul_eq_div_div, div_eq_mul_one_div (2 / (2 : ℝ) ^ h)]
    rw [← mul_sum, geom]
    linarith only [mul_le_mul_of_nonneg_left (sub_le_self (2 : ℝ) (by positivity : 0 ≤ 2 / (2 : ℝ) ^ k))
      (by positivity : 0 ≤ 2 / (2 : ℝ) ^ h), show (2 / (2 : ℝ) ^ h) * 2 = 4 / (2 : ℝ) ^ h by ring]
  change _ ≤ 7 / 8 + h * U + 4 / (2 : ℝ) ^ h + y / 16
  linarith only [hearly, hx, hh, hh', hy]

lemma finite_bound (S : Finset ℕ) (hf : IsSubsetSumFree (S : Set ℕ)) : ∑ a ∈ S, 1 / (a : ℝ) ≤ 399 / 100 := by
  let N := (∑ a ∈ S, a) + 100 * S.card + 1
  have hN : N ≤ L N := by have := (Nat.lt_two_pow_self (n := N)).le; dsimp [L]; omega
  have eq : F (S : Set ℕ) (L N) = S := by
    ext a; rw [memF]; refine ⟨fun h => h.2, fun ha => ⟨⟨(hf a ha).1, ?_⟩, ha⟩⟩
    exact (show a ≤ N by have := single_le_sum (s := S) (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) ha; dsimp [N]; omega).trans hN
  have herr : (S.card : ℝ) / ((L N : ℝ) + 1) ≤ 1 / 100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have : 100 * (S.card : ℝ) ≤ L N := by exact_mod_cast (show 100 * S.card ≤ N by dsimp [N]; omega).trans hN
    linarith
  obtain ⟨y, h, hp⟩ := prefix_bound (S : Set ℕ) hf
  have hfirst : piece (S : Set ℕ) 0 16 = ∑ v ∈ F (S : Set ℕ) 16, ((1 : ℝ) / v - 1 / 17) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, abel]
    change _ = piece (S : Set ℕ) 0 16 + ((C (S : Set ℕ) 16 : ℝ) / (16 + 1)) - ((C (S : Set ℕ) 16 : ℝ) * (1 / 17)); ring
  have he := abel (S : Set ℕ) (L N)
  rw [join_blocks, hfirst] at he; unfold C at he hfirst; rw [eq] at he
  linarith only [he, hfirst, hp, tail (S : Set ℕ) hf N y h, herr]

def Blist : List ℕ :=
  [1, 2, 4, 8] ++ (List.range 55).map (fun i => 25 + 24 * i) ++ (List.range 46).map (fun i => 36167 + 24 * i)

def T : ℕ := 1725553

def mask : List ℕ → ℕ
  | [] => 1
  | a :: L => mask L ||| (mask L <<< a)

lemma mask_spec (L : List ℕ) : ∀ C : Finset ℕ, (∀ x ∈ C, x ∈ L) → (mask L).testBit (∑ i ∈ C, i) = true := by
  induction L with
  | nil => intro C hC; have hC' : C = ∅ := eq_empty_of_forall_notMem fun x hx => (by simpa using hC x hx); subst hC'; simp [mask]
  | cons a L ih =>
    intro C hC; rw [mask, Nat.testBit_or]
    by_cases ha : a ∈ C
    · have h1 := ih (C.erase a) fun x hx => (List.mem_cons.mp (hC x (mem_of_mem_erase hx))).elim
        (fun h => absurd h (ne_of_mem_erase hx)) id
      rw [← add_sum_erase C (fun i => i) ha, Nat.testBit_shiftLeft]; simp [h1]
    · have h1 := ih C fun x hx => (List.mem_cons.mp (hC x hx)).elim (fun h => absurd (h ▸ hx) ha) id
      simp [h1]

theorem B_check : ∀ a ∈ Blist, (mask (Blist.filter (· < a))).testBit a = false := by decide +kernel
theorem B_lt : ∀ a ∈ Blist, 0 < a ∧ a < T := by decide +kernel
theorem B_sum : (Blist.map id).sum = T - 1 := by decide +kernel
theorem B_nodup : Blist.Nodup := by decide +kernel
theorem B_val : 2064 * 10 ^ 9 < (Blist.map (fun b => 10 ^ 12 / b)).sum + 2 * 10 ^ 12 / T := by decide +kernel

def A : Set ℕ := (↑Blist.toFinset : Set ℕ) ∪ Set.range (fun i : ℕ => T * 2 ^ i)
lemma T_pos : 0 < T := by decide
lemma tail_inj : Function.Injective (fun i : ℕ => T * 2 ^ i) :=
  fun _ _ h => Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left T_pos h)

lemma geom_nat (i : ℕ) : ∑ j ∈ range i, T * 2 ^ j + T = T * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, pow_succ]; have : T * (2 ^ i * 2) = T * 2 ^ i + T * 2 ^ i := (by ring); omega

lemma A_sumfree : IsSubsetSumFree A := by
  intro a ha; rcases ha with ha | ⟨i, rfl⟩
  · have haL : a ∈ Blist := by simpa using ha
    refine ⟨(B_lt a haL).1, fun ⟨C, hC, hsum⟩ => ?_⟩
    have h := mask_spec (Blist.filter (· < a)) C fun x hx => by
      have hx' := hC hx
      rcases hx'.1 with h | ⟨j, rfl⟩
      · exact List.mem_filter.mpr ⟨by simpa using h, by simpa using hx'.2⟩
      · have h1 : T * 2 ^ j < a := hx'.2; have := (B_lt a haL).2
        have : T ≤ T * 2 ^ j := Nat.le_mul_of_pos_right T (by positivity); omega
    rw [← hsum, B_check a haL] at h; exact Bool.false_ne_true h
  · refine ⟨Nat.mul_pos T_pos (by positivity), fun ⟨C, hC, hsum⟩ => ?_⟩
    let R := (range i).image (T * 2 ^ ·)
    have hsub : C ⊆ Blist.toFinset ∪ R := fun x hx => by
      rcases (hC hx).1 with h | ⟨j, rfl⟩
      · exact mem_union_left _ (by simpa using h)
      · exact mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr
          ((Nat.pow_lt_pow_iff_right (by norm_num)).mp (Nat.lt_of_mul_lt_mul_left (hC hx).2)), rfl⟩)
    have h1 := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have h2 := sum_union_inter (s₁ := Blist.toFinset) (s₂ := R) (f := fun x : ℕ => x)
    beta_reduce at h1 h2
    have h3 : ∑ x ∈ Blist.toFinset, x = T - 1 := List.sum_toFinset id B_nodup ▸ B_sum
    have h4 : ∑ x ∈ R, x = ∑ j ∈ range i, T * 2 ^ j := sum_image fun _ _ _ _ h => tail_inj h
    have h5 := geom_nat i; have hT := T_pos; have : T * 2 ^ i = ∑ x ∈ C, x := hsum; omega

lemma A_hasSum : HasSum (fun a : A => (1 : ℝ) / (a : ℕ)) (∑ b ∈ Blist.toFinset, (1 : ℝ) / b + 2 / T) := by
  have hdisj : Disjoint (↑Blist.toFinset : Set ℕ) (Set.range (fun i : ℕ => T * 2 ^ i)) := Set.disjoint_left.mpr <| by
    rintro x hx ⟨j, rfl⟩
    have := (B_lt _ (by simpa using hx)).2; have : T ≤ T * 2 ^ j := Nat.le_mul_of_pos_right T (by positivity); omega
  refine (Finset.hasSum Blist.toFinset (fun b : ℕ => (1 : ℝ) / b)).add_disjoint hdisj ?_
  refine (Function.Injective.hasSum_range_iff (α := ℝ) (f := fun b : ℕ => (1 : ℝ) / b) tail_inj).mpr ?_
  convert hasSum_geometric_two' ((2 : ℝ) / T) using 1
  funext n; have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast T_pos.ne'
  simp only [Function.comp_apply]; push_cast; field_simp

lemma A_val : (2.064 : ℝ) < ∑ b ∈ Blist.toFinset, (1 : ℝ) / b + 2 / T := by
  have h1 : (∑ b ∈ Blist.toFinset, ((10 ^ 12 / b : ℕ) : ℝ)) / (10 ^ 12 : ℕ) ≤ ∑ b ∈ Blist.toFinset, (1 : ℝ) / b := by
    rw [sum_div]; refine sum_le_sum fun b hb => ?_
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (B_lt b (by simpa using hb)).1
    rw [div_le_div_iff₀ (by positivity) hb0]
    linarith [(le_div_iff₀ hb0).mp (Nat.cast_div_le (α := ℝ) (m := 10 ^ 12) (n := b))]
  have h2 : ((2 * 10 ^ 12 / T : ℕ) : ℝ) / (10 ^ 12 : ℕ) ≤ 2 / T := by
    have hT0 : (0 : ℝ) < T := by exact_mod_cast T_pos
    rw [div_le_div_iff₀ (by positivity) hT0]
    have := (le_div_iff₀ hT0).mp (Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 12) (n := T)); push_cast at this ⊢; linarith
  have h3 : ((2064 * 10 ^ 9 : ℕ) : ℝ) < ((∑ b ∈ Blist.toFinset, (10 ^ 12 / b) + 2 * 10 ^ 12 / T : ℕ) : ℝ) := by
    have := B_val; rw [← List.sum_toFinset (fun b => 10 ^ 12 / b) B_nodup] at this; exact_mod_cast this
  have h4 := div_lt_div_of_pos_right h3 (by positivity : (0 : ℝ) < (10 ^ 12 : ℕ))
  rw [show ((∑ b ∈ Blist.toFinset, (10 ^ 12 / b) + 2 * 10 ^ 12 / T : ℕ) : ℝ) / (10 ^ 12 : ℕ) =
    (∑ b ∈ Blist.toFinset, ((10 ^ 12 / b : ℕ) : ℝ)) / (10 ^ 12 : ℕ) + ((2 * 10 ^ 12 / T : ℕ) : ℝ) / (10 ^ 12 : ℕ) by
    push_cast; ring] at h4
  linarith [show (2.064 : ℝ) = ((2064 * 10 ^ 9 : ℕ) : ℝ) / (10 ^ 12 : ℕ) by norm_num]

lemma main : type_of% @Erdos876.erdos_876.variants.recip_sum_bounds := by
  have hle : ∀ x ∈ {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}, x ≤ (399 / 100 : ℝ) := by
    rintro x ⟨A', _, hf, hs⟩
    refine le_of_tendsto hs (Filter.Eventually.of_forall fun u => ?_)
    let S := u.image Subtype.val
    have inc : (S : Set ℕ) ⊆ A' := by rintro _ hv; obtain ⟨a, _, rfl⟩ := mem_image.mp hv; exact a.property
    simpa [S, sum_image (f := Subtype.val) Subtype.val_injective.injOn] using finite_bound S
      fun a ha => ⟨(hf a (inc ha)).1, fun bad => (hf a (inc ha)).2 (subsetSums_mono (Set.inter_subset_inter_left _ inc) bad)⟩
  have Ainf : A.Infinite := (Set.infinite_range_of_injective tail_inj).mono Set.subset_union_right
  unfold maxRecipSum
  exact ⟨lt_of_lt_of_le A_val (le_csSup ⟨399 / 100, hle⟩ ⟨A, Ainf, A_sumfree, A_hasSum⟩),
    lt_of_le_of_lt (csSup_le ⟨_, A, Ainf, A_sumfree, A_hasSum⟩ hle) (by norm_num)⟩

end E876

theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.recip_sum_bounds :=
  E876.main
