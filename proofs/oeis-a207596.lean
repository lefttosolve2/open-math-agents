import OMAStatements.S_oeis_a207596
import Mathlib

/-!
# Proof of OEIS A207596

We prove the generating function and linear recurrence for `a n`, the number of `n × 5` binary
arrays avoiding `0 0 0` and `0 1 0` horizontally and `0 0 1` and `1 0 1` vertically.

Key observation:
- Avoiding `(0, 0, 0)` and `(0, 1, 0)` horizontally is equivalent to requiring that no two entries
  at horizontal distance 2 are both `0`. There are `15` such rows.
- Avoiding `(0, 0, 1)` and `(1, 0, 1)` vertically is equivalent to requiring that in every column,
  rows `1, ..., n - 1` are weakly decreasing (row `0` is completely unconstrained vertically).
- Each weakly decreasing column of length `m = n - 1` is uniquely determined by its number of
  leading `1`s `k ∈ {0, ..., m}`, and two columns avoid `(0, 0)` in all `m` rows iff at least one
  of them is all `1`s (`k = m`).
- Counting valid height tuples `(k_0, k_2, k_4)` and `(k_1, k_3)` independently yields the exact
  closed form `a (m + 1) = 15 * (2 * m ^ 3 + 7 * m ^ 2 + 5 * m + 1)`, from which both the
  degree-4 linear recurrence and the rational generating function follow immediately.
-/

namespace OMA.P_oeis_a207596

open OMA.S_oeis_a207596

/-- A row of length 5 is horizontally valid iff no two entries at distance 2 are both `0`. -/
def validRow (r : Fin 5 → Fin 2) : Prop :=
  ∀ j : Fin 3, ¬ (r ⟨j.1, by omega⟩ = 0 ∧ r ⟨j.1 + 2, by omega⟩ = 0)

instance : DecidablePred validRow := fun r => by
  unfold validRow
  infer_instance

lemma validRow_card :
    (Finset.univ.filter (fun r : Fin 5 → Fin 2 => validRow r)).card = 15 := by
  decide

/-- Weakly decreasing column of length `m` with `k` leading ones. -/
def colOf (m : ℕ) (k : Fin (m + 1)) : Fin m → Fin 2 :=
  fun t => if t.1 < k.1 then 1 else 0

lemma colOf_step (m : ℕ) (k : Fin (m + 1)) (i : Fin m) (h : i.1 + 1 < m) :
    colOf m k ⟨i.1 + 1, h⟩ ≤ colOf m k i := by
  unfold colOf
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Fin.zero_le _
  · exact le_rfl

lemma colOf_inj (m : ℕ) : Function.Injective (colOf m) := by
  intro k1 k2 h
  by_contra hne
  have hval : k1.1 ≠ k2.1 := fun heq => hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · have ht := congrFun h ⟨k1.1, by omega⟩
    simp [colOf, hlt] at ht
  · have ht := congrFun h ⟨k2.1, by omega⟩
    simp [colOf, hlt] at ht

lemma antitone_of_step {m : ℕ} {f : Fin m → Fin 2}
    (hstep : ∀ i : Fin m, ∀ h : i.1 + 1 < m, f ⟨i.1 + 1, h⟩ ≤ f i)
    (a b : Fin m) (hab : a.1 ≤ b.1) : f b ≤ f a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    have hlt : a.1 + d < m := by omega
    have h1 : f ⟨a.1 + d, hlt⟩ ≤ f a := ih ⟨a.1 + d, hlt⟩ (by dsimp only; omega) rfl
    have h2 : f ⟨a.1 + d + 1, by omega⟩ ≤ f ⟨a.1 + d, hlt⟩ := hstep ⟨a.1 + d, hlt⟩ (by dsimp only; omega)
    have hb : b = ⟨a.1 + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hb]
    exact le_trans h2 h1

lemma fin2_eq_one_of_ne_zero (x : Fin 2) (hx : x ≠ 0) : x = 1 := by
  apply Fin.ext
  have h1 : x.1 ≠ 0 := fun h => hx (Fin.ext h)
  have h2 : x.1 < 2 := x.2
  omega

lemma exists_colOf {m : ℕ} (f : Fin m → Fin 2)
    (hstep : ∀ i : Fin m, ∀ h : i.1 + 1 < m, f ⟨i.1 + 1, h⟩ ≤ f i) :
    ∃ k : Fin (m + 1), f = colOf m k := by
  classical
  by_cases h0 : ∃ t : ℕ, ∃ ht : t < m, f ⟨t, ht⟩ = 0
  · let k := Nat.find h0
    have hk_spec : ∃ ht : k < m, f ⟨k, ht⟩ = 0 := Nat.find_spec h0
    rcases hk_spec with ⟨hk_lt, hfk⟩
    refine ⟨⟨k, by omega⟩, funext fun t => ?_⟩
    unfold colOf
    dsimp only
    split_ifs with ht
    · apply fin2_eq_one_of_ne_zero
      intro hft
      exact Nat.find_min h0 ht ⟨t.2, hft⟩
    · have hle : f t ≤ f ⟨k, hk_lt⟩ := antitone_of_step hstep ⟨k, hk_lt⟩ t (by dsimp only; omega)
      rw [hfk] at hle
      exact le_antisymm hle (Fin.zero_le _)
  · refine ⟨⟨m, Nat.lt_succ_self m⟩, funext fun t => ?_⟩
    unfold colOf
    dsimp only
    rw [if_pos t.2]
    apply fin2_eq_one_of_ne_zero
    intro hft
    exact h0 ⟨t.1, t.2, hft⟩

/-- Valid height tuples for rows `1 .. m` of a 5-column array. -/
def validHeights (m : ℕ) (k : Fin 5 → Fin (m + 1)) : Prop :=
  ((k 0).1 = m ∨ (k 2).1 = m) ∧
  ((k 1).1 = m ∨ (k 3).1 = m) ∧
  ((k 2).1 = m ∨ (k 4).1 = m)

instance (m : ℕ) : DecidablePred (validHeights m) := fun k => by
  unfold validHeights
  infer_instance

/-- Build an `(m + 1) × 5` array from row `0` and column heights `k`. -/
def buildArr (m : ℕ) (r : Fin 5 → Fin 2) (k : Fin 5 → Fin (m + 1)) :
    Fin (m + 1) → Fin 5 → Fin 2 :=
  fun i j => if h : i.1 = 0 then r j else colOf m (k j) ⟨i.1 - 1, by omega⟩

lemma fin2_val_ne_000_010 (a b c : Fin 2) :
    (((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 0, 0) ∧ ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 1, 0)) ↔
    ¬ (a = 0 ∧ c = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma fin2_val_ne_001_101 (a b c : Fin 2) :
    (((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 0, 1) ∧ ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (1, 0, 1)) ↔
    c ≤ b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma avoids_iff_rows_and_cols (m : ℕ) (x : Fin (m + 1) → Fin 5 → Fin 2) :
    avoids x = true ↔
      (∀ i : Fin (m + 1), validRow (x i)) ∧
      (∀ j : Fin 5, ∀ i : Fin m, ∀ h : i.1 + 1 < m,
        x ⟨i.1 + 2, by omega⟩ j ≤ x ⟨i.1 + 1, by omega⟩ j) := by
  unfold avoids
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hH, hV⟩
    refine ⟨?_, ?_⟩
    · intro i j
      have hij := hH i.1 i.2 j.1 (by omega)
      simp only [OMA.S_oeis_a207596.get, i.2, show j.1 < 5 by omega, show j.1 + 1 < 5 by omega,
        show j.1 + 2 < 5 by omega, and_self, ↓reduceDIte] at hij
      exact (fin2_val_ne_000_010 _ _ _).mp hij
    · intro j i h
      have hij := hV i.1 (by omega) j.1 j.2
      simp only [OMA.S_oeis_a207596.get, j.2, show i.1 < m + 1 by omega, show i.1 + 1 < m + 1 by omega,
        show i.1 + 2 < m + 1 by omega, and_self, ↓reduceDIte] at hij
      exact (fin2_val_ne_001_101 _ _ _).mp hij
  · rintro ⟨hH, hV⟩
    refine ⟨?_, ?_⟩
    · intro i hi j hj
      have hij := hH ⟨i, hi⟩ ⟨j, by omega⟩
      simp only [OMA.S_oeis_a207596.get, hi, show j < 5 by omega, show j + 1 < 5 by omega,
        show j + 2 < 5 by omega, and_self, ↓reduceDIte]
      exact (fin2_val_ne_000_010 _ _ _).mpr hij
    · intro i hi j hj
      have hij := hV ⟨j, hj⟩ ⟨i, by omega⟩ (by dsimp only; omega)
      simp only [OMA.S_oeis_a207596.get, hj, show i < m + 1 by omega, show i + 1 < m + 1 by omega,
        show i + 2 < m + 1 by omega, and_self, ↓reduceDIte]
      exact (fin2_val_ne_001_101 _ _ _).mpr hij

lemma colOf_pair_ok (m : ℕ) (k1 k2 : Fin (m + 1)) :
    (∀ t : Fin m, ¬ (colOf m k1 t = 0 ∧ colOf m k2 t = 0)) ↔
    (k1.1 = m ∨ k2.1 = m) := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hm : 0 < m := by omega
    have ht := h ⟨m - 1, by omega⟩
    have h1 : colOf m k1 ⟨m - 1, by omega⟩ = 0 := by
      unfold colOf
      dsimp only
      rw [if_neg (by omega)]
    have h2 : colOf m k2 ⟨m - 1, by omega⟩ = 0 := by
      unfold colOf
      dsimp only
      rw [if_neg (by omega)]
    exact ht ⟨h1, h2⟩
  · intro h t ⟨h1, h2⟩
    unfold colOf at h1 h2
    rcases h with h | h
    · rw [if_pos (by omega)] at h1
      exact absurd h1 (by decide)
    · rw [if_pos (by omega)] at h2
      exact absurd h2 (by decide)

lemma avoids_buildArr (m : ℕ) (r : Fin 5 → Fin 2) (k : Fin 5 → Fin (m + 1))
    (hr : validRow r) (hk : validHeights m k) :
    avoids (buildArr m r k) = true := by
  rw [avoids_iff_rows_and_cols]
  refine ⟨?_, ?_⟩
  · intro i j
    by_cases hi : i.1 = 0
    · simp only [buildArr, hi, ↓reduceDIte]
      exact hr j
    · simp only [buildArr, hi, ↓reduceDIte]
      fin_cases j
      · exact (colOf_pair_ok m (k 0) (k 2)).mpr hk.1 ⟨i.1 - 1, by omega⟩
      · exact (colOf_pair_ok m (k 1) (k 3)).mpr hk.2.1 ⟨i.1 - 1, by omega⟩
      · exact (colOf_pair_ok m (k 2) (k 4)).mpr hk.2.2 ⟨i.1 - 1, by omega⟩
  · intro j i h
    simp only [buildArr, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
    have hsub : i.1 + 2 - 1 = i.1 + 1 := by omega
    simp only [hsub]
    exact colOf_step m (k j) i h

lemma a_succ_eq_card_prod (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1) → Fin 5 → Fin 2)).filter (fun x => avoids x)).card =
      (Finset.univ.filter (fun r : Fin 5 → Fin 2 => validRow r)).card *
      (Finset.univ.filter (fun k : Fin 5 → Fin (m + 1) => validHeights m k)).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => buildArr m p.1 p.2)
    (fun p hp => ?_)
    (fun p1 _ p2 _ h => ?_)
    (fun x hx => ?_)
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact avoids_buildArr m p.1 p.2 hp.1 hp.2
  · rcases p1 with ⟨r1, k1⟩
    rcases p2 with ⟨r2, k2⟩
    have hr : r1 = r2 := by
      funext j
      have h0 := congrFun (congrFun h 0) j
      simp [buildArr] at h0
      exact h0
    have hk : k1 = k2 := by
      funext j
      apply colOf_inj m
      funext t
      have ht := congrFun (congrFun h ⟨t.1 + 1, by omega⟩) j
      simp [buildArr] at ht
      exact ht
    exact Prod.ext hr hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [avoids_iff_rows_and_cols] at hx
    rcases hx with ⟨hH, hV⟩
    have hex : ∀ j : Fin 5, ∃ k : Fin (m + 1), (fun t : Fin m => x ⟨t.1 + 1, by omega⟩ j) = colOf m k :=
      fun j => exists_colOf _ (fun i h => hV j i h)
    classical
    let k : Fin 5 → Fin (m + 1) := fun j => Classical.choose (hex j)
    have hk_eq : ∀ j : Fin 5, ∀ t : Fin m, x ⟨t.1 + 1, by omega⟩ j = colOf m (k j) t :=
      fun j t => congrFun (Classical.choose_spec (hex j)) t
    have hk_valid : validHeights m k := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← colOf_pair_ok]
        intro t
        rw [← hk_eq 0 t, ← hk_eq 2 t]
        exact hH ⟨t.1 + 1, by omega⟩ 0
      · rw [← colOf_pair_ok]
        intro t
        rw [← hk_eq 1 t, ← hk_eq 3 t]
        exact hH ⟨t.1 + 1, by omega⟩ 1
      · rw [← colOf_pair_ok]
        intro t
        rw [← hk_eq 2 t, ← hk_eq 4 t]
        exact hH ⟨t.1 + 1, by omega⟩ 2
    refine ⟨(x 0, k), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hH 0, hk_valid⟩
    · funext i j
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp [buildArr]
      · simp only [buildArr, hi, ↓reduceDIte]
        rw [← hk_eq j ⟨i.1 - 1, by omega⟩]
        congr 1
        apply Fin.ext
        dsimp only
        omega

lemma card_triple (m : ℕ) :
    (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) =>
      (p.1.1 = m ∨ p.2.1.1 = m) ∧ (p.2.1.1 = m ∨ p.2.2.1 = m))).card =
      (m + 1) ^ 2 + m := by
  let S := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) =>
    (p.1.1 = m ∨ p.2.1.1 = m) ∧ (p.2.1.1 = m ∨ p.2.2.1 = m))
  have hsplit : (S.filter (fun p => p.2.1.1 = m)).card +
      (S.filter (fun p => ¬ p.2.1.1 = m)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2.1.1 = m)
  have h1 : (S.filter (fun p => p.2.1.1 = m)).card = (m + 1) ^ 2 := by
    have heq : S.filter (fun p => p.2.1.1 = m) =
        (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).image
          (fun q => (q.1, Fin.last m, q.2)) := by
      ext ⟨a, b, c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨_, hb⟩
        exact ⟨(a, c), rfl, Fin.ext (by simp [Fin.last, hb]), rfl⟩
      · rintro ⟨⟨a', c'⟩, rfl, rfl, rfl⟩
        simp [Fin.last]
    rw [heq, Finset.card_image_of_injective]
    · simp [sq]
    · intro q1 q2 h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.2
  have h2 : (S.filter (fun p => ¬ p.2.1.1 = m)).card = m := by
    have heq : S.filter (fun p => ¬ p.2.1.1 = m) =
        ((Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m)).image
          (fun b => (Fin.last m, b, Fin.last m)) := by
      ext ⟨a, b, c⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hb⟩
        have ha : a = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        have hc : c = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        refine ⟨b, ?_, ha.symm, rfl, hc.symm⟩
        intro hbl
        exact hb (by rw [hbl]; simp [Fin.last])
      · rintro ⟨b', hb', rfl, rfl, rfl⟩
        refine ⟨⟨Or.inl (by simp [Fin.last]), Or.inr (by simp [Fin.last])⟩, ?_⟩
        intro hbm
        exact hb' (Fin.ext (by simp [Fin.last, hbm]))
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    · intro b1 b2 h
      simp only [Prod.mk.injEq] at h
      exact h.2.1
  change S.card = (m + 1) ^ 2 + m
  rw [← hsplit, h1, h2]

lemma card_pair (m : ℕ) :
    (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) =>
      p.1.1 = m ∨ p.2.1 = m)).card =
      2 * m + 1 := by
  let S := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1.1 = m ∨ p.2.1 = m)
  have hsplit : (S.filter (fun p => p.1.1 = m)).card +
      (S.filter (fun p => ¬ p.1.1 = m)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1.1 = m)
  have h1 : (S.filter (fun p => p.1.1 = m)).card = m + 1 := by
    have heq : S.filter (fun p => p.1.1 = m) =
        (Finset.univ : Finset (Fin (m + 1))).image (fun b => (Fin.last m, b)) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨_, ha⟩
        exact ⟨b, Fin.ext (by simp [Fin.last, ha]), rfl⟩
      · rintro ⟨b', rfl, rfl⟩
        simp [Fin.last]
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro b1 b2 h
      simp only [Prod.mk.injEq] at h
      exact h.2
  have h2 : (S.filter (fun p => ¬ p.1.1 = m)).card = m := by
    have heq : S.filter (fun p => ¬ p.1.1 = m) =
        ((Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m)).image
          (fun a => (a, Fin.last m)) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, ha⟩
        have hb : b = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        refine ⟨a, ?_, rfl, hb.symm⟩
        intro hal
        exact ha (by rw [hal]; simp [Fin.last])
      · rintro ⟨a', ha', rfl, rfl⟩
        refine ⟨Or.inr (by simp [Fin.last]), ?_⟩
        intro ham
        exact ha' (Fin.ext (by simp [Fin.last, ham]))
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    · intro a1 a2 h
      simp only [Prod.mk.injEq] at h
      exact h.1
  change S.card = 2 * m + 1
  rw [← hsplit, h1, h2]
  ring

lemma validHeights_card (m : ℕ) :
    (Finset.univ.filter (fun k : Fin 5 → Fin (m + 1) => validHeights m k)).card =
      ((m + 1) ^ 2 + m) * (2 * m + 1) := by
  rw [← card_triple m, ← card_pair m, ← Finset.card_product]
  refine Finset.card_bij
    (fun k _ => ((k 0, k 2, k 4), (k 1, k 3)))
    (fun k hk => ?_)
    (fun k1 _ k2 _ h => ?_)
    (fun p hp => ?_)
  · rw [Finset.mem_filter] at hk
    have hkv := hk.2
    unfold validHeights at hkv
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hkv.1, hkv.2.2⟩, hkv.2.1⟩
  · simp only [Prod.mk.injEq] at h
    funext j
    fin_cases j
    · exact h.1.1
    · exact h.2.1
    · exact h.1.2.1
    · exact h.2.2
    · exact h.1.2.2
  · rcases p with ⟨⟨a0, a2, a4⟩, ⟨a1, a3⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨![a0, a1, a2, a3, a4], ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold validHeights
      exact ⟨hp.1.1, hp.2, hp.1.2⟩
    · simp

lemma a_succ (m : ℕ) :
    a (m + 1) = 15 * (2 * (m : ℤ) ^ 3 + 7 * (m : ℤ) ^ 2 + 5 * (m : ℤ) + 1) := by
  unfold a
  rw [a_succ_eq_card_prod, validRow_card, validHeights_card]
  push_cast
  ring

lemma recurrence_part :
    ∀ n : ℕ, 5 ≤ n → (a n : ℚ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h3 : m + 5 - 3 = m + 2 := by omega
  have h4 : m + 5 - 4 = m + 1 := by omega
  rw [h1, h2, h3, h4]
  have ha5 := a_succ (m + 4)
  have ha4 := a_succ (m + 3)
  have ha3 := a_succ (m + 2)
  have ha2 := a_succ (m + 1)
  have ha1 := a_succ m
  simp only [ha5, ha4, ha3, ha2, ha1]
  push_cast
  ring

open PowerSeries in
lemma gf_part :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 4 : PowerSeries ℚ) =
      15 * X * (1 + 11 * X + X ^ 2 - X ^ 3) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ))
  have hX4 : ((1 - X) ^ 4 : PowerSeries ℚ) =
      1 - C 4 * X + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4 := by
    simp only [map_ofNat]
    ring
  have hRHS : (15 * X * (1 + 11 * X + X ^ 2 - X ^ 3) : PowerSeries ℚ) =
      C 15 * X + C 165 * X ^ 2 + C 15 * X ^ 3 - C 15 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hX4, hRHS]
  have hmul :
      F * (1 - C 4 * X + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4) =
      F - C 4 * (F * X ^ 1) + C 6 * (F * X ^ 2) - C 4 * (F * X ^ 3) + F * X ^ 4 := by
    ring
  rw [hmul]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X]
  rcases n with _ | _ | _ | _ | _ | m
  · simp [F]
  · simp [F, a_succ 0]
  · simp [F, a_succ 0, a_succ 1]
    norm_num
  · simp [F, a_succ 0, a_succ 1, a_succ 2]
    norm_num
  · simp [F, a_succ 0, a_succ 1, a_succ 2, a_succ 3]
    norm_num
  · have hm5 : m + 1 + 1 + 1 + 1 + 1 = m + 5 := by omega
    rw [hm5]
    have h5 : ¬ (m + 5 < 1) := by omega
    have h4 : ¬ (m + 4 < 1) := by omega
    have h3 : ¬ (m + 3 < 1) := by omega
    have h2 : ¬ (m + 2 < 1) := by omega
    have h1 : ¬ (m + 1 < 1) := by omega
    simp only [F, coeff_mk, coeff_C, h5, h4, h3, h2, h1, ↓reduceIte,
      show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
      show 4 ≤ m + 5 by omega,
      show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 ≠ 1 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
      show m + 1 ≠ 0 by omega, mul_zero, add_zero, sub_zero]
    have hrec := recurrence_part (m + 5) (by omega)
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at hrec
    linarith

end OMA.P_oeis_a207596

theorem OMA.solution : type_of% @OMA.S_oeis_a207596.main :=
  ⟨OMA.P_oeis_a207596.gf_part, OMA.P_oeis_a207596.recurrence_part⟩
