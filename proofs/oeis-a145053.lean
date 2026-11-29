import OMAStatements.S_oeis_a145053
import Mathlib

namespace OMA.OeisA145053

open Finset
open Classical

def qCnt (n a : ℕ) : ℕ := ((range n).filter (fun i => i % 3 = a)).card

lemma qCnt_three_mul (k : ℕ) : qCnt (3 * k) 0 = k ∧ qCnt (3 * k) 1 = k ∧ qCnt (3 * k) 2 = k := by
  induction k with
  | zero => simp [qCnt]
  | succ k ih =>
    have h0 : 3 * (k + 1) = 3 * k + 3 := by omega
    have step : ∀ a < 3, qCnt (3 * k + 3) a = qCnt (3 * k) a + 1 := by
      intro a ha
      dsimp [qCnt]
      rw [range_add_one, range_add_one, range_add_one]
      simp only [filter_insert]
      have r0 : (3 * k) % 3 = 0 := by omega
      have r1 : (3 * k + 1) % 3 = 1 := by omega
      have r2 : (3 * k + 2) % 3 = 2 := by omega
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        simp [r0, r1, r2, card_insert_of_notMem]
    exact ⟨by rw [h0, step 0 (by omega), ih.1],
      by rw [h0, step 1 (by omega), ih.2.1],
      by rw [h0, step 2 (by omega), ih.2.2]⟩

lemma qCnt_succ_mod (n a : ℕ) : qCnt (n + 1) a = qCnt n a + if n % 3 = a then 1 else 0 := by
  dsimp [qCnt]
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl

lemma qCnt_three_mul_add_one (k : ℕ) :
    qCnt (3 * k + 1) 0 = k + 1 ∧ qCnt (3 * k + 1) 1 = k ∧ qCnt (3 * k + 1) 2 = k := by
  have h := qCnt_three_mul k
  have r0 : (3 * k) % 3 = 0 := by omega
  exact ⟨by rw [qCnt_succ_mod, r0, h.1]; simp,
    by rw [qCnt_succ_mod, r0, h.2.1]; simp,
    by rw [qCnt_succ_mod, r0, h.2.2]; simp⟩

lemma qCnt_three_mul_add_two (k : ℕ) :
    qCnt (3 * k + 2) 0 = k + 1 ∧ qCnt (3 * k + 2) 1 = k + 1 ∧ qCnt (3 * k + 2) 2 = k := by
  have h := qCnt_three_mul_add_one k
  have r1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : qCnt (3 * k + 1 + 1) 0 = qCnt (3 * k + 1) 0 + if (3 * k + 1) % 3 = 0 then 1 else 0 :=
    qCnt_succ_mod _ 0
  have h3 : qCnt (3 * k + 1 + 1) 1 = qCnt (3 * k + 1) 1 + if (3 * k + 1) % 3 = 1 then 1 else 0 :=
    qCnt_succ_mod _ 1
  have h4 : qCnt (3 * k + 1 + 1) 2 = qCnt (3 * k + 1) 2 + if (3 * k + 1) % 3 = 2 then 1 else 0 :=
    qCnt_succ_mod _ 2
  rw [show 3 * k + 2 = 3 * k + 1 + 1 by omega]
  rw [h2, h3, h4, r1, h.1, h.2.1, h.2.2]
  simp

noncomputable def GoodRect (m n : ℕ) : Finset (Fin m → Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range 3).filter fun G =>
    ∀ (i : ℕ) (j : ℕ) (hi : i + 3 ≤ m) (hj : j + 3 ≤ n),
      ∑ di : Fin 3, ∑ dj : Fin 3, G ⟨i + di.1, by omega⟩ ⟨j + dj.1, by omega⟩ = 2

lemma goodRect_entry_le {n : ℕ} (hn : 3 ≤ n) {f : ℕ → ℕ → ℕ}
    (hf : OMA.S_oeis_a145053.Good n f) {i j : ℕ} (hi : i < n) (hj : j < n) : f i j ≤ 2 := by
  let ti := min i (n - 3)
  let tj := min j (n - 3)
  have hti : ti + 3 ≤ n := by dsimp [ti]; omega
  have htj : tj + 3 ≤ n := by dsimp [tj]; omega
  have hdi : i - ti < 3 := by dsimp [ti]; omega
  have hdj : j - tj < 3 := by dsimp [tj]; omega
  have hsum := hf.2 ti tj hti htj
  have hid1 : ti + (i - ti) = i := by dsimp [ti]; omega
  have hid2 : tj + (j - tj) = j := by dsimp [tj]; omega
  have hterm : f i j ≤ ∑ di ∈ range 3, ∑ dj ∈ range 3, f (ti + di) (tj + dj) := by
    calc
      f i j = f (ti + (i - ti)) (tj + (j - tj)) := by rw [hid1, hid2]
      _ ≤ ∑ dj ∈ range 3, f (ti + (i - ti)) (tj + dj) :=
          single_le_sum (f := fun dj => f (ti + (i - ti)) (tj + dj))
            (fun _ _ => Nat.zero_le _) (mem_range.mpr hdj)
      _ ≤ ∑ di ∈ range 3, ∑ dj ∈ range 3, f (ti + di) (tj + dj) :=
          single_le_sum (f := fun di => ∑ dj ∈ range 3, f (ti + di) (tj + dj))
            (fun _ _ => Nat.zero_le _) (mem_range.mpr hdi)
  omega

lemma ncard_Good_eq {n : ℕ} (hn : 3 ≤ n) :
    Set.ncard {f : ℕ → ℕ → ℕ | OMA.S_oeis_a145053.Good n f} = (GoodRect n n).card := by
  rw [← Set.ncard_coe_finset (GoodRect n n)]
  refine Set.ncard_congr (fun (f : ℕ → ℕ → ℕ) _ (i j : Fin n) => f i.1 j.1) ?_ ?_ ?_
  · intro f hf
    rw [GoodRect, mem_coe, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (goodRect_entry_le hn hf i.2 j.2)
    · intro i j hi hj
      have hs := hf.2 i j hi hj
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [sum_range_succ, sum_range_zero, zero_add] at hs
      exact hs
  · intro f g hf hg hfg
    ext i j
    by_cases hi : i < n <;> by_cases hj : j < n
    · exact congrFun (congrFun hfg ⟨i, hi⟩) ⟨j, hj⟩
    · rw [hf.1 i j (Or.inr (by omega)), hg.1 i j (Or.inr (by omega))]
    · rw [hf.1 i j (Or.inl (by omega)), hg.1 i j (Or.inl (by omega))]
    · rw [hf.1 i j (Or.inl (by omega)), hg.1 i j (Or.inl (by omega))]
  · intro G hG
    rw [GoodRect, mem_coe, mem_filter] at hG
    refine ⟨fun i j => if h : i < n ∧ j < n then G ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i j hij
        dsimp only
        rw [dif_neg (by omega)]
      · intro i j hi hj
        have hs := hG.2 i j hi hj
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at hs
        simp only [sum_range_succ, sum_range_zero, zero_add]
        simp only [show i + 0 < n ∧ j + 0 < n by omega, show i + 0 < n ∧ j + 1 < n by omega,
          show i + 0 < n ∧ j + 2 < n by omega, show i + 1 < n ∧ j + 0 < n by omega,
          show i + 2 < n ∧ j + 0 < n by omega]
        exact hs
    · ext i j
      dsimp only
      rw [dif_pos ⟨i.2, j.2⟩]

noncomputable def GoodRowFin (n : ℕ) (s : Fin (n - 2) → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range 3).filter fun v =>
    ∀ (j : ℕ) (hj : j + 3 ≤ n),
      v ⟨j, by omega⟩ + v ⟨j + 1, by omega⟩ + v ⟨j + 2, by omega⟩ = s ⟨j, by omega⟩

noncomputable def TripleSet (n : ℕ) : Finset (Fin 3 → Fin (n - 2) → ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range 3).filter fun r =>
    ∀ j : Fin (n - 2), r 0 j + r 1 j + r 2 j = 2

lemma mod3_lt_three (i : ℕ) : i % 3 < 3 := Nat.mod_lt i (by decide)

lemma goodRect_card_eq_sum {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (GoodRect m n).card =
      ∑ r ∈ TripleSet n,
        (GoodRowFin n (r 0)).card ^ qCnt m 0 *
        (GoodRowFin n (r 1)).card ^ qCnt m 1 *
        (GoodRowFin n (r 2)).card ^ qCnt m 2 := by
  let F (r : Fin 3 → Fin (n - 2) → ℕ) : Finset (Fin m → Fin n → ℕ) :=
    Fintype.piFinset fun i : Fin m => GoodRowFin n (r ⟨i.1 % 3, mod3_lt_three i.1⟩)
  have hdisj : (TripleSet n : Set (Fin 3 → Fin (n - 2) → ℕ)).PairwiseDisjoint F := by
    intro r hr r' hr' hrr'
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro G hGr hGr'
    apply hrr'
    ext u j
    rw [Fintype.mem_piFinset] at hGr hGr'
    have hu : (u : ℕ) < m := lt_of_lt_of_le u.2 hm
    have hG1 := (mem_filter.mp (hGr ⟨u.1, hu⟩)).2 j.1 (by omega)
    have hG2 := (mem_filter.mp (hGr' ⟨u.1, hu⟩)).2 j.1 (by omega)
    have hum : u.1 % 3 = u.1 := Nat.mod_eq_of_lt u.2
    simp only [hum, Fin.eta] at hG1 hG2
    exact hG1.symm.trans hG2
  have hunion : GoodRect m n = (TripleSet n).biUnion F := by
    ext G
    rw [mem_biUnion]
    constructor
    · intro hG
      rw [GoodRect, mem_filter, Fintype.mem_piFinset] at hG
      rcases hG with ⟨hGmem, hGsum⟩
      let r : Fin 3 → Fin (n - 2) → ℕ := fun u j =>
        G ⟨u.1, lt_of_lt_of_le u.2 hm⟩ ⟨j.1, by omega⟩ +
        G ⟨u.1, lt_of_lt_of_le u.2 hm⟩ ⟨j.1 + 1, by omega⟩ +
        G ⟨u.1, lt_of_lt_of_le u.2 hm⟩ ⟨j.1 + 2, by omega⟩
      have hper : ∀ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j + 3 ≤ n),
          G ⟨i, hi⟩ ⟨j, by omega⟩ + G ⟨i, hi⟩ ⟨j + 1, by omega⟩ + G ⟨i, hi⟩ ⟨j + 2, by omega⟩ =
            r ⟨i % 3, mod3_lt_three i⟩ ⟨j, by omega⟩ := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi j hj
          by_cases hi3 : i < 3
          · have hmod : i % 3 = i := Nat.mod_eq_of_lt hi3
            simp [r, hmod]
          · have hsub1 := hGsum (i - 3) j (by omega) hj
            have hsub2 := hGsum (i - 2) j (by omega) hj
            simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at hsub1 hsub2
            have hmod : i % 3 = (i - 3) % 3 := by omega
            have hprev := ih (i - 3) (by omega) (by omega) j hj
            simp only [hmod]
            have e1 : i - 3 + 1 = i - 2 := by omega
            have e2 : i - 3 + 2 = i - 2 + 1 := by omega
            have e3 : i - 2 + 2 = i := by omega
            simp only [e1, e2, e3] at hsub1 hsub2
            omega
      have hr : r ∈ TripleSet n := by
        rw [TripleSet, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun u => Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_, ?_⟩
        · have h0 := hGsum 0 j.1 hm (by omega)
          simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero] at h0
          rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2) with h | h | h <;>
            simp [r, h] <;> omega
        · intro j
          have h0 := hGsum 0 j.1 hm (by omega)
          simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero] at h0
          exact h0
      refine ⟨r, hr, Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact hGmem i
      · intro j hj
        exact hper i.1 i.2 j hj
    · rintro ⟨r, hr, hGF⟩
      rw [TripleSet, mem_filter] at hr
      rw [Fintype.mem_piFinset] at hGF
      rw [GoodRect, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => (mem_filter.mp (hGF i)).1, ?_⟩
      intro i j hi hj
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
      have h0 := (mem_filter.mp (hGF ⟨i, by omega⟩)).2 j hj
      have h1 := (mem_filter.mp (hGF ⟨i + 1, by omega⟩)).2 j hj
      have h2 := (mem_filter.mp (hGF ⟨i + 2, by omega⟩)).2 j hj
      have hsum := hr.2 ⟨j, by omega⟩
      rw [h0, h1, h2]
      have r0 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases r0 with hm0 | hm1 | hm2
      · simp [hm0, show (i + 1) % 3 = 1 by omega, show (i + 2) % 3 = 2 by omega]
        exact hsum
      · simp [hm1, show (i + 1) % 3 = 2 by omega, show (i + 2) % 3 = 0 by omega]
        omega
      · simp [hm2, show (i + 1) % 3 = 0 by omega, show (i + 2) % 3 = 1 by omega]
        omega
  rw [hunion, card_biUnion hdisj]
  refine sum_congr rfl fun r _ => ?_
  dsimp [F]
  rw [Fintype.card_piFinset]
  have hprod : (∏ i : Fin m, (GoodRowFin n (r ⟨i.1 % 3, mod3_lt_three i.1⟩)).card) =
      ∏ a : Fin 3, (GoodRowFin n (r a)).card ^ qCnt m a.1 := by
    rw [← Finset.prod_fiberwise univ (fun i : Fin m => (⟨i.1 % 3, mod3_lt_three i.1⟩ : Fin 3))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcon : (∏ i ∈ univ.filter (fun i : Fin m => (⟨i.1 % 3, mod3_lt_three i.1⟩ : Fin 3) = a),
        (GoodRowFin n (r ⟨i.1 % 3, mod3_lt_three i.1⟩)).card) =
        ∏ _i ∈ univ.filter (fun i : Fin m => (⟨i.1 % 3, mod3_lt_three i.1⟩ : Fin 3) = a),
          (GoodRowFin n (r a)).card :=
      Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [hcon, Finset.prod_const]
    congr 1
    dsimp [qCnt]
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hi
      exact mem_filter.mpr ⟨mem_range.mpr i.2, hi⟩
    · intro i _ j _ hij; exact Fin.ext hij
    · intro i hi
      rw [mem_filter, mem_range] at hi
      exact ⟨⟨i, hi.1⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext hi.2⟩, rfl⟩
  rw [hprod, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]

-- Exact counting of GoodRect 3 n by column sums
def Simplex (k : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ => range 3).filter fun y => y 0 + y 1 + y 2 = k

lemma simplex_card_0 : (Simplex 0).card = 1 := by decide
lemma simplex_card_1 : (Simplex 1).card = 3 := by decide
lemma simplex_card_2 : (Simplex 2).card = 6 := by decide

lemma simplex_card_eq {k : ℕ} (hk : k ≤ 2) :
    (Simplex k).card = if k = 0 then 1 else if k = 1 then 3 else 6 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp [simplex_card_0]
  · simp [simplex_card_1]
  · simp [simplex_card_2]

lemma goodRect3_card {n : ℕ} (hn : 3 ≤ n) :
    (GoodRect 3 n).card =
      (6 ^ qCnt n 0 + 6 ^ qCnt n 1 + 6 ^ qCnt n 2) +
      (3 ^ (qCnt n 0 + qCnt n 1) + 3 ^ (qCnt n 0 + qCnt n 2) + 3 ^ (qCnt n 1 + qCnt n 2)) := by
  let colFin (y : Fin 3 → ℕ) : Finset (Fin 3 → Fin n → ℕ) :=
    (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range 3).filter fun G =>
      ∀ j : Fin n,
        G 0 j + G 1 j + G 2 j = y ⟨j.1 % 3, mod3_lt_three j.1⟩
  have hdisj : (Simplex 2 : Set (Fin 3 → ℕ)).PairwiseDisjoint colFin := by
    intro y hy y' hy' hyy'
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro G hG hG'
    apply hyy'
    ext a
    have ha : (a : ℕ) < n := lt_of_lt_of_le a.2 hn
    have h1 := (mem_filter.mp hG).2 ⟨a.1, ha⟩
    have h2 := (mem_filter.mp hG').2 ⟨a.1, ha⟩
    have ham : a.1 % 3 = a.1 := Nat.mod_eq_of_lt a.2
    simp only [ham, Fin.eta] at h1 h2
    exact h1.symm.trans h2
  have hunion : GoodRect 3 n = (Simplex 2).biUnion colFin := by
    ext G
    rw [mem_biUnion]
    constructor
    · intro hG
      rw [GoodRect, mem_filter, Fintype.mem_piFinset] at hG
      rcases hG with ⟨hGmem, hGsum⟩
      let y : Fin 3 → ℕ := fun a =>
        G 0 ⟨a.1, lt_of_lt_of_le a.2 hn⟩ +
        G 1 ⟨a.1, lt_of_lt_of_le a.2 hn⟩ +
        G 2 ⟨a.1, lt_of_lt_of_le a.2 hn⟩
      have hper : ∀ (j : ℕ) (hj : j < n),
          G 0 ⟨j, hj⟩ + G 1 ⟨j, hj⟩ + G 2 ⟨j, hj⟩ = y ⟨j % 3, mod3_lt_three j⟩ := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_cases hj3 : j < 3
          · have hmod : j % 3 = j := Nat.mod_eq_of_lt hj3
            simp [y, hmod]
          · have hs1 := hGsum 0 (j - 3) le_rfl (by omega)
            have hs2 := hGsum 0 (j - 2) le_rfl (by omega)
            have f0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
            have f1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
            have f2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
            simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero,
              f0, f1, f2] at hs1 hs2
            have hmod : j % 3 = (j - 3) % 3 := by omega
            have hprev := ih (j - 3) (by omega) (by omega)
            simp only [hmod]
            have e1 : j - 3 + 1 = j - 2 := by omega
            have e2 : j - 3 + 2 = j - 2 + 1 := by omega
            have e3 : j - 2 + 2 = j := by omega
            simp only [e1, e2, e3] at hs1 hs2
            omega
      have hy : y ∈ Simplex 2 := by
        rw [Simplex, mem_filter, Fintype.mem_piFinset]
        have hs0 := hGsum 0 0 le_rfl hn
        have f0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        have f1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        have f2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
          f0, f1, f2] at hs0
        refine ⟨fun a => mem_range.mpr ?_, ?_⟩
        · fin_cases a <;> dsimp [y] <;> omega
        · dsimp [y]
          omega
      refine ⟨y, hy, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hGmem, fun j => hper j.1 j.2⟩⟩
    · rintro ⟨y, hy, hG⟩
      rw [Simplex, mem_filter] at hy
      rw [mem_filter, Fintype.mem_piFinset] at hG
      rw [GoodRect, mem_filter, Fintype.mem_piFinset]
      refine ⟨hG.1, fun i j hi hj => ?_⟩
      obtain rfl : i = 0 := by omega
      have f0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
      have f1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      have f2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero,
        f0, f1, f2]
      have h0 := hG.2 ⟨j, by omega⟩
      have h1 := hG.2 ⟨j + 1, by omega⟩
      have h2 := hG.2 ⟨j + 2, by omega⟩
      have hsum := hy.2
      have r0 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases r0 with hm0 | hm1 | hm2
      · simp [hm0, show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega] at h0 h1 h2
        omega
      · simp [hm1, show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega] at h0 h1 h2
        omega
      · simp [hm2, show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega] at h0 h1 h2
        omega
  have hcol_card : ∀ y ∈ Simplex 2,
      (colFin y).card =
        (Simplex (y 0)).card ^ qCnt n 0 *
        (Simplex (y 1)).card ^ qCnt n 1 *
        (Simplex (y 2)).card ^ qCnt n 2 := by
    intro y hy
    rw [Simplex, mem_filter] at hy
    have hbij : (colFin y).card =
        (Fintype.piFinset fun j : Fin n => Simplex (y ⟨j.1 % 3, mod3_lt_three j.1⟩)).card := by
      refine Finset.card_bij (fun G _ j i => G i j) ?_ ?_ ?_
      · intro G hG
        rw [mem_filter, Fintype.mem_piFinset] at hG
        rw [Fintype.mem_piFinset]
        intro j
        rw [Simplex, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Fintype.mem_piFinset.mp (hG.1 i) j, hG.2 j⟩
      · intro G hG G' hG' hGG'
        ext i j
        exact congrFun (congrFun hGG' j) i
      · intro H hH
        rw [Fintype.mem_piFinset] at hH
        refine ⟨fun i j => H j i, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp (mem_filter.mp (hH j)).1 i,
          fun j => (mem_filter.mp (hH j)).2⟩, rfl⟩
    rw [hbij, Fintype.card_piFinset]
    have hprod : (∏ j : Fin n, (Simplex (y ⟨j.1 % 3, mod3_lt_three j.1⟩)).card) =
        ∏ a : Fin 3, (Simplex (y a)).card ^ qCnt n a.1 := by
      rw [← Finset.prod_fiberwise univ (fun j : Fin n => (⟨j.1 % 3, mod3_lt_three j.1⟩ : Fin 3))]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcon : (∏ j ∈ univ.filter (fun j : Fin n => (⟨j.1 % 3, mod3_lt_three j.1⟩ : Fin 3) = a),
          (Simplex (y ⟨j.1 % 3, mod3_lt_three j.1⟩)).card) =
          ∏ _j ∈ univ.filter (fun j : Fin n => (⟨j.1 % 3, mod3_lt_three j.1⟩ : Fin 3) = a),
            (Simplex (y a)).card :=
        Finset.prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hcon, Finset.prod_const]
      congr 1
      dsimp [qCnt]
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hj
        exact mem_filter.mpr ⟨mem_range.mpr j.2, hj⟩
      · intro j _ j' _ hjj'; exact Fin.ext hjj'
      · intro j hj
        rw [mem_filter, mem_range] at hj
        exact ⟨⟨j, hj.1⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext hj.2⟩, rfl⟩
    rw [hprod, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hunion, card_biUnion hdisj, sum_congr rfl hcol_card]
  have hS2 : Simplex 2 = {![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
    decide
  rw [hS2]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [simplex_card_0, simplex_card_1, simplex_card_2, pow_add]
  ring

-- Structure of GoodRowFin n s via dSeq, mVal, xMin, kVal
def dSeq {n : ℕ} (s : Fin (n - 2) → ℕ) (a t : ℕ) : ℤ :=
  ∑ u ∈ range t,
    if h : a + 3 * u + 1 < n - 2 then
      (s ⟨a + 3 * u + 1, h⟩ : ℤ) - (s ⟨a + 3 * u, by omega⟩ : ℤ)
    else 0

lemma goodRow_dSeq {n : ℕ} (hn : 3 ≤ n) {s : Fin (n - 2) → ℕ} {v : Fin n → ℕ}
    (hv : v ∈ GoodRowFin n s) :
    ∀ (a t : ℕ) (_ha : a < 3) (ht : a + 3 * t < n),
      (v ⟨a + 3 * t, ht⟩ : ℤ) = (v ⟨a, by omega⟩ : ℤ) + dSeq s a t := by
  intro a t ha ht
  induction t with
  | zero => simp [dSeq]
  | succ t ih =>
    have hprev := ih (by omega)
    have hs1 := (mem_filter.mp hv).2 (a + 3 * t) (by omega)
    have hs2 := (mem_filter.mp hv).2 (a + 3 * t + 1) (by omega)
    have hdiff : (v ⟨a + 3 * (t + 1), by omega⟩ : ℤ) - (v ⟨a + 3 * t, by omega⟩ : ℤ) =
        (s ⟨a + 3 * t + 1, by omega⟩ : ℤ) - (s ⟨a + 3 * t, by omega⟩ : ℤ) := by
      have e1 : a + 3 * t + 1 + 1 = a + 3 * t + 2 := by omega
      have e2 : a + 3 * t + 1 + 2 = a + 3 * (t + 1) := by omega
      simp only [e1, e2] at hs2
      omega
    dsimp [dSeq] at hprev ⊢
    rw [sum_range_succ, dif_pos (by omega : a + 3 * t + 1 < n - 2)]
    omega

def mVal (n : ℕ) (s : Fin (n - 2) → ℕ) (a : ℕ) : ℤ :=
  (insert (0 : ℤ) (((range n).filter (fun j => j % 3 = a)).image (fun j => -dSeq s a (j / 3)))).max'
    (insert_nonempty _ _)

lemma mVal_ge_neg_dSeq {n : ℕ} {s : Fin (n - 2) → ℕ} {j : ℕ} (hj : j < n) :
    -dSeq s (j % 3) (j / 3) ≤ mVal n s (j % 3) := by
  refine le_max' _ _ (mem_insert_of_mem ?_)
  rw [mem_image]
  exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, rfl⟩, rfl⟩

lemma mVal_nonneg (n : ℕ) (s : Fin (n - 2) → ℕ) (a : ℕ) : 0 ≤ mVal n s a :=
  le_max' _ _ (mem_insert_self _ _)

lemma mVal_attained {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {a : ℕ} (ha : a < 3) :
    ∃ j < n, j % 3 = a ∧ mVal n s a = -dSeq s a (j / 3) := by
  let S := ((range n).filter (fun j => j % 3 = a)).image (fun j => -dSeq s a (j / 3))
  have ha0 : 0 ∈ S := mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.mod_eq_of_lt ha⟩,
    by rw [Nat.div_eq_of_lt ha]; simp [dSeq]⟩
  have hne : S.Nonempty := ⟨0, ha0⟩
  have hmem := max'_mem S hne
  rw [mem_image] at hmem
  rcases hmem with ⟨j, hj, hjeq⟩
  rw [mem_filter, mem_range] at hj
  refine ⟨j, hj.1, hj.2, ?_⟩
  have h1 : S.max' hne ≤ mVal n s a := max'_le S hne _ fun z hz => le_max' _ _ (mem_insert_of_mem hz)
  have h2 : mVal n s a ≤ S.max' hne := max'_le _ _ _ fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact le_max' S 0 ha0
    · exact le_max' S z hz
  omega

def xMin (n : ℕ) (s : Fin (n - 2) → ℕ) (j : ℕ) : ℕ :=
  (mVal n s (j % 3) + dSeq s (j % 3) (j / 3)).toNat

lemma xMin_cast {n : ℕ} {s : Fin (n - 2) → ℕ} {j : ℕ} (hj : j < n) :
    (xMin n s j : ℤ) = mVal n s (j % 3) + dSeq s (j % 3) (j / 3) := by
  dsimp [xMin]
  have hle := mVal_ge_neg_dSeq (s := s) hj
  omega

lemma xMin_zero_mod {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {a : ℕ} (ha : a < 3) :
    ∃ j < n, j % 3 = a ∧ xMin n s j = 0 := by
  rcases mVal_attained hn s ha with ⟨j, hj, hmod, heq⟩
  refine ⟨j, hj, hmod, ?_⟩
  have hc := xMin_cast (s := s) hj
  rw [hmod, heq] at hc
  omega

lemma xMin_at_lt3 {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {a : ℕ} (ha : a < 3) :
    (xMin n s a : ℤ) = mVal n s a := by
  have hc := xMin_cast (s := s) (by omega : a < n)
  rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] at hc
  simp [dSeq] at hc
  exact hc

lemma dSeq_step {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {j : ℕ} (hj : j + 3 < n) :
    dSeq s ((j + 3) % 3) ((j + 3) / 3) - dSeq s (j % 3) (j / 3) =
      (s ⟨j + 1, by omega⟩ : ℤ) - (s ⟨j, by omega⟩ : ℤ) := by
  have hmod : (j + 3) % 3 = j % 3 := by omega
  have hdiv : (j + 3) / 3 = j / 3 + 1 := by omega
  have hrec : j % 3 + 3 * (j / 3) = j := Nat.mod_add_div j 3
  rw [hmod, hdiv]
  dsimp [dSeq]
  rw [sum_range_succ, dif_pos (by omega : j % 3 + 3 * (j / 3) + 1 < n - 2)]
  simp only [hrec]
  ring

lemma xMin_step {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {j : ℕ} (hj : j + 3 < n) :
    (xMin n s (j + 3) : ℤ) - (xMin n s j : ℤ) =
      (s ⟨j + 1, by omega⟩ : ℤ) - (s ⟨j, by omega⟩ : ℤ) := by
  rw [xMin_cast (by omega), xMin_cast (by omega)]
  have hmod : (j + 3) % 3 = j % 3 := by omega
  rw [hmod]
  have hds := dSeq_step hn s hj
  rw [hmod] at hds
  omega

lemma xMin_window_const {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) {j : ℕ} (hj : j + 2 < n) :
    (s ⟨j, by omega⟩ : ℤ) - ((xMin n s j : ℤ) + (xMin n s (j + 1) : ℤ) + (xMin n s (j + 2) : ℤ)) =
      (s ⟨0, by omega⟩ : ℤ) - (mVal n s 0 + mVal n s 1 + mVal n s 2) := by
  induction j with
  | zero =>
    rw [xMin_at_lt3 hn s (by omega), xMin_at_lt3 hn s (by omega), xMin_at_lt3 hn s (by omega)]
  | succ j ih =>
    have hprev := ih (by omega)
    have hstep := xMin_step hn s (by omega : j + 3 < n)
    rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]
    omega

def kVal (n : ℕ) (s : Fin (n - 2) → ℕ) : ℤ :=
  if h : 0 < n - 2 then (s ⟨0, h⟩ : ℤ) - (mVal n s 0 + mVal n s 1 + mVal n s 2) else 0

lemma kVal_eq {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2) → ℕ) :
    kVal n s = (s ⟨0, by omega⟩ : ℤ) - (mVal n s 0 + mVal n s 1 + mVal n s 2) :=
  dif_pos (by omega)

lemma goodRow_nonempty_kVal {n : ℕ} (hn : 3 ≤ n) {s : Fin (n - 2) → ℕ}
    (hs : (GoodRowFin n s).Nonempty) :
    0 ≤ kVal n s ∧ kVal n s ≤ (s ⟨0, by omega⟩ : ℤ) := by
  rcases hs with ⟨v, hv⟩
  have hm : ∀ (a : ℕ) (ha : a < 3), mVal n s a ≤ (v ⟨a, by omega⟩ : ℤ) := by
    intro a ha
    dsimp [mVal]
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Nat.cast_nonneg _
    · rw [mem_image] at hz
      rcases hz with ⟨j, hj, rfl⟩
      rw [mem_filter, mem_range] at hj
      have hd := goodRow_dSeq hn hv a (j / 3) ha (by omega)
      have hid : a + 3 * (j / 3) = j := by rw [← hj.2]; exact Nat.mod_add_div j 3
      simp only [hid] at hd
      omega
  have hs0 := (mem_filter.mp hv).2 0 hn
  simp only [zero_add] at hs0
  have hm0 := hm 0 (by omega)
  have hm1 := hm 1 (by omega)
  have hm2 := hm 2 (by omega)
  have mn0 := mVal_nonneg n s 0
  have mn1 := mVal_nonneg n s 1
  have mn2 := mVal_nonneg n s 2
  rw [kVal_eq hn s]
  omega

lemma kVal_le_s {n : ℕ} (hn : 3 ≤ n) {s : Fin (n - 2) → ℕ} (_hk : 0 ≤ kVal n s) :
    ∀ j : Fin (n - 2), kVal n s ≤ (s j : ℤ) := by
  intro j
  have hw := xMin_window_const hn s (by omega : j.1 + 2 < n)
  simp only [Fin.eta] at hw
  rw [kVal_eq hn s]
  omega

lemma goodRow_iff_xMin {n : ℕ} (hn : 3 ≤ n) {s : Fin (n - 2) → ℕ}
    (hs_le : ∀ j : Fin (n - 2), s j ≤ 2) (hk : 0 ≤ kVal n s) (v : Fin n → ℕ) :
    v ∈ GoodRowFin n s ↔
      ∃ y ∈ Simplex (kVal n s).toNat, ∀ j : Fin n, v j = xMin n s j + y ⟨j.1 % 3, mod3_lt_three j.1⟩ := by
  constructor
  · intro hv
    have hm : ∀ a : Fin 3, mVal n s a.1 ≤ (v ⟨a.1, lt_of_lt_of_le a.2 hn⟩ : ℤ) := by
      intro a
      dsimp [mVal]
      apply max'_le
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Nat.cast_nonneg _
      · rw [mem_image] at hz
        rcases hz with ⟨j, hj, rfl⟩
        rw [mem_filter, mem_range] at hj
        have hd := goodRow_dSeq hn hv a.1 (j / 3) a.2 (by omega)
        have hid : a.1 + 3 * (j / 3) = j := by rw [← hj.2]; exact Nat.mod_add_div j 3
        simp only [hid] at hd
        omega
    let y : Fin 3 → ℕ := fun a => ((v ⟨a.1, lt_of_lt_of_le a.2 hn⟩ : ℤ) - mVal n s a.1).toNat
    have hy_cast : ∀ a : Fin 3, (y a : ℤ) = (v ⟨a.1, lt_of_lt_of_le a.2 hn⟩ : ℤ) - mVal n s a.1 := by
      intro a; dsimp [y]; have := hm a; omega
    have hs0 := (mem_filter.mp hv).2 0 hn
    simp only [zero_add] at hs0
    have hysum : y 0 + y 1 + y 2 = (kVal n s).toNat := by
      have h0 := hy_cast 0; have h1 := hy_cast 1; have h2 := hy_cast 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
      rw [kVal_eq hn s] at hk ⊢
      omega
    have hk2 : (kVal n s).toNat ≤ 2 := by
      have := hs_le ⟨0, by omega⟩
      have mn0 := mVal_nonneg n s 0; have mn1 := mVal_nonneg n s 1; have mn2 := mVal_nonneg n s 2
      rw [kVal_eq hn s] at hk ⊢; omega
    have hy_lt : ∀ a : Fin 3, y a < 3 := by
      intro a; fin_cases a
      · change y 0 < 3; omega
      · change y 1 < 3; omega
      · change y 2 < 3; omega
    refine ⟨y, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => mem_range.mpr (hy_lt a), hysum⟩, ?_⟩
    intro j
    have hd := goodRow_dSeq hn hv (j.1 % 3) (j.1 / 3) (mod3_lt_three j.1)
      (by rw [Nat.mod_add_div]; exact j.2)
    have hid : j.1 % 3 + 3 * (j.1 / 3) = j.1 := Nat.mod_add_div j.1 3
    have hxj := xMin_cast (s := s) j.2
    have hyj := hy_cast ⟨j.1 % 3, mod3_lt_three j.1⟩
    dsimp only at hyj
    simp only [hid, Fin.eta] at hd
    omega
  · rintro ⟨y, hy, hvy⟩
    rw [Simplex, mem_filter] at hy
    rw [GoodRowFin, mem_filter, Fintype.mem_piFinset]
    have hwin : ∀ (j : ℕ) (hj : j + 3 ≤ n),
        v ⟨j, by omega⟩ + v ⟨j + 1, by omega⟩ + v ⟨j + 2, by omega⟩ = s ⟨j, by omega⟩ := by
      intro j hj
      have hw := xMin_window_const hn s (by omega : j + 2 < n)
      rw [← kVal_eq hn s] at hw
      have hv0 := hvy ⟨j, by omega⟩
      have hv1 := hvy ⟨j + 1, by omega⟩
      have hv2 := hvy ⟨j + 2, by omega⟩
      dsimp only at hv0 hv1 hv2
      have hys := hy.2
      have f0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
      have f1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      have f2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      have r0 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases r0 with hm0 | hm1 | hm2
      · simp only [hm0, show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega,
          f0, f1, f2] at hv1 hv2 hv0
        omega
      · simp only [hm1, show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega,
          f0, f1, f2] at hv1 hv2 hv0
        omega
      · simp only [hm2, show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega,
          f0, f1, f2] at hv1 hv2 hv0
        omega
    refine ⟨fun j => mem_range.mpr ?_, hwin⟩
    let tj := min j.1 (n - 3)
    have htj : tj + 3 ≤ n := by dsimp [tj]; omega
    have hw := hwin tj htj
    have hsj := hs_le ⟨tj, by omega⟩
    have hcases : j.1 = tj ∨ j.1 = tj + 1 ∨ j.1 = tj + 2 := by dsimp [tj]; omega
    rcases hcases with h | h | h
    · have : v j = v ⟨tj, by omega⟩ := congrArg v (Fin.ext h)
      omega
    · have : v j = v ⟨tj + 1, by omega⟩ := congrArg v (Fin.ext h)
      omega
    · have : v j = v ⟨tj + 2, by omega⟩ := congrArg v (Fin.ext h)
      omega

lemma card_goodRowFin {n : ℕ} (hn : 3 ≤ n) {s : Fin (n - 2) → ℕ}
    (hs_le : ∀ j : Fin (n - 2), s j ≤ 2) (hk : 0 ≤ kVal n s) :
    (GoodRowFin n s).card = (Simplex (kVal n s).toNat).card := by
  refine Finset.card_bij
    (fun v _ => fun a : Fin 3 => v ⟨a.1, lt_of_lt_of_le a.2 hn⟩ - xMin n s a.1) ?_ ?_ ?_
  · intro v hv
    rcases (goodRow_iff_xMin hn hs_le hk v).mp hv with ⟨y, hy, hvy⟩
    have hEq : (fun a : Fin 3 => v ⟨a.1, lt_of_lt_of_le a.2 hn⟩ - xMin n s a.1) = y := by
      ext a
      rw [hvy ⟨a.1, lt_of_lt_of_le a.2 hn⟩]
      simp only [Nat.mod_eq_of_lt a.2, Fin.eta]
      omega
    rw [hEq]
    exact hy
  · intro v hv v' hv' hvv'
    rcases (goodRow_iff_xMin hn hs_le hk v).mp hv with ⟨y, _, hvy⟩
    rcases (goodRow_iff_xMin hn hs_le hk v').mp hv' with ⟨y', _, hvy'⟩
    have hy_eq : y = y' := by
      ext a
      have ha := congrFun hvv' a
      rw [hvy ⟨a.1, lt_of_lt_of_le a.2 hn⟩, hvy' ⟨a.1, lt_of_lt_of_le a.2 hn⟩] at ha
      simp only [Nat.mod_eq_of_lt a.2, Fin.eta] at ha
      omega
    ext j
    rw [hvy j, hvy' j, hy_eq]
  · intro y hy
    refine ⟨fun j => xMin n s j.1 + y ⟨j.1 % 3, mod3_lt_three j.1⟩,
      (goodRow_iff_xMin hn hs_le hk _).mpr ⟨y, hy, fun _ => rfl⟩, ?_⟩
    ext a
    simp [Nat.mod_eq_of_lt a.2]

-- Classify nonempty TripleSet elements
noncomputable def ValidTriple (n : ℕ) : Finset (Fin 3 → Fin (n - 2) → ℕ) :=
  (TripleSet n).filter fun r =>
    (GoodRowFin n (r 0)).Nonempty ∧ (GoodRowFin n (r 1)).Nonempty ∧ (GoodRowFin n (r 2)).Nonempty

lemma tripleSet_sum_eq_valid {n : ℕ} (m : ℕ) (hm : 3 ≤ m) (_hn : 3 ≤ n) :
    (∑ r ∈ TripleSet n,
        (GoodRowFin n (r 0)).card ^ qCnt m 0 *
        (GoodRowFin n (r 1)).card ^ qCnt m 1 *
        (GoodRowFin n (r 2)).card ^ qCnt m 2) =
      ∑ r ∈ ValidTriple n,
        (GoodRowFin n (r 0)).card ^ qCnt m 0 *
        (GoodRowFin n (r 1)).card ^ qCnt m 1 *
        (GoodRowFin n (r 2)).card ^ qCnt m 2 := by
  symm
  refine Finset.sum_subset (filter_subset _ _) fun r hr hnot => ?_
  rw [ValidTriple, mem_filter] at hnot
  have hq0 : qCnt m 0 ≠ 0 := by
    have : 0 ∈ (range m).filter (fun i => i % 3 = 0) := mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩
    exact Finset.card_pos.mpr ⟨0, this⟩ |>.ne'
  have hq1 : qCnt m 1 ≠ 0 := by
    have : 1 ∈ (range m).filter (fun i => i % 3 = 1) := mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩
    exact Finset.card_pos.mpr ⟨1, this⟩ |>.ne'
  have hq2 : qCnt m 2 ≠ 0 := by
    have : 2 ∈ (range m).filter (fun i => i % 3 = 2) := mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩
    exact Finset.card_pos.mpr ⟨2, this⟩ |>.ne'
  by_cases h0 : (GoodRowFin n (r 0)).Nonempty
  · by_cases h1 : (GoodRowFin n (r 1)).Nonempty
    · have h2ne : ¬ (GoodRowFin n (r 2)).Nonempty := fun h2 => hnot ⟨hr, h0, h1, h2⟩
      have h2 := Finset.not_nonempty_iff_eq_empty.mp h2ne
      simp [h2, zero_pow hq2]
    · have h1e := Finset.not_nonempty_iff_eq_empty.mp h1
      simp [h1e, zero_pow hq1]
  · have h0e := Finset.not_nonempty_iff_eq_empty.mp h0
    simp [h0e, zero_pow hq0]

lemma validTriple_k_sum_le {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 → Fin (n - 2) → ℕ}
    (hr : r ∈ ValidTriple n) :
    kVal n (r 0) + kVal n (r 1) + kVal n (r 2) ≤ 2 ∧
    0 ≤ kVal n (r 0) ∧ 0 ≤ kVal n (r 1) ∧ 0 ≤ kVal n (r 2) := by
  rw [ValidTriple, TripleSet, mem_filter, mem_filter] at hr
  have hk0 := goodRow_nonempty_kVal hn hr.2.1
  have hk1 := goodRow_nonempty_kVal hn hr.2.2.1
  have hk2 := goodRow_nonempty_kVal hn hr.2.2.2
  have hsum := hr.1.2 ⟨0, by omega⟩
  omega

lemma validTriple_card_eq {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 → Fin (n - 2) → ℕ}
    (hr : r ∈ ValidTriple n) (u : Fin 3) :
    (GoodRowFin n (r u)).card =
      if kVal n (r u) = 0 then 1 else if kVal n (r u) = 1 then 3 else 6 := by
  have hk := validTriple_k_sum_le hn hr
  rw [ValidTriple, TripleSet, mem_filter, mem_filter, Fintype.mem_piFinset] at hr
  have hle : ∀ j : Fin (n - 2), r u j ≤ 2 := fun j =>
    Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp (hr.1.1 u) j))
  have hku : 0 ≤ kVal n (r u) ∧ kVal n (r u) ≤ 2 := by
    fin_cases u
    · change 0 ≤ kVal n (r 0) ∧ kVal n (r 0) ≤ 2; omega
    · change 0 ≤ kVal n (r 1) ∧ kVal n (r 1) ≤ 2; omega
    · change 0 ≤ kVal n (r 2) ∧ kVal n (r 2) ≤ 2; omega
  rw [card_goodRowFin hn hle hku.1, simplex_card_eq (by omega)]
  have hc : (kVal n (r u)).toNat = 0 ↔ kVal n (r u) = 0 := by omega
  have hc1 : (kVal n (r u)).toNat = 1 ↔ kVal n (r u) = 1 := by omega
  simp [hc, hc1]

-- Buckets of ValidTriple n:
-- B_116: some k_u = 2 (exactly 3 constant triples)
-- B_133: two k_u = 1 (exactly 3 constant triples)
-- B_113: exactly one k_u = 1 and the other two = 0
-- B_111: all three k_u = 0

lemma validTriple_k_two_iff {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 → Fin (n - 2) → ℕ}
    (hr : r ∈ ValidTriple n) {u : Fin 3} (hu : kVal n (r u) = 2) :
    ∀ j : Fin (n - 2), r u j = 2 := by
  intro j
  have hk := validTriple_k_sum_le hn hr
  have hku : 0 ≤ kVal n (r u) := by fin_cases u <;> omega
  have hle_j := kVal_le_s hn hku j
  rw [ValidTriple, TripleSet, mem_filter, mem_filter, Fintype.mem_piFinset] at hr
  have hlt := mem_range.mp (Fintype.mem_piFinset.mp (hr.1.1 u) j)
  omega

lemma validTriple_two_k_one_iff {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 → Fin (n - 2) → ℕ}
    (hr : r ∈ ValidTriple n) {u v : Fin 3} (huv : u ≠ v)
    (hu : kVal n (r u) = 1) (hv : kVal n (r v) = 1) :
    ∀ j : Fin (n - 2), r u j = 1 ∧ r v j = 1 := by
  intro j
  have hk := validTriple_k_sum_le hn hr
  have l0 := kVal_le_s hn hk.2.1 j
  have l1 := kVal_le_s hn hk.2.2.1 j
  have l2 := kVal_le_s hn hk.2.2.2 j
  rw [ValidTriple, TripleSet, mem_filter, mem_filter] at hr
  have hsum := hr.1.2 j
  have f0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have f1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have f2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases u <;> fin_cases v <;> dsimp only at hu hv ⊢ <;> simp only [f0, f1, f2] at hu hv ⊢
  · exact absurd rfl huv
  · omega
  · omega
  · omega
  · exact absurd rfl huv
  · omega
  · omega
  · omega
  · exact absurd rfl huv

-- Constant row-sum sequences give ValidTriple
lemma const_seq_mem_goodRow {n : ℕ} (_hn : 3 ≤ n) (c : ℕ) (hc : c ≤ 2) :
    (fun j : Fin n => if j.1 % 3 = 0 then c else 0) ∈ GoodRowFin n (fun _ => c) := by
  rw [GoodRowFin, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun j => mem_range.mpr (by split_ifs <;> omega), fun j hj => ?_⟩
  have r0 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases r0 with h | h | h
  · simp [h, show (j + 1) % 3 = 1 by omega, show (j + 2) % 3 = 2 by omega]
  · simp [h, show (j + 1) % 3 = 2 by omega, show (j + 2) % 3 = 0 by omega]
  · simp [h, show (j + 1) % 3 = 0 by omega, show (j + 2) % 3 = 1 by omega]

lemma const_seq_kVal {n : ℕ} (hn : 3 ≤ n) (c : ℕ) :
    kVal n (fun _ => c) = c := by
  have hm : ∀ a < 3, mVal n (fun _ : Fin (n - 2) => c) a = 0 := by
    intro a ha
    dsimp [mVal]
    have hdz : ∀ u t, dSeq (fun _ : Fin (n - 2) => c) u t = 0 := by
      intro u t; dsimp [dSeq]; simp
    have himg : ((range n).filter (fun j => j % 3 = a)).image
        (fun j => -dSeq (fun _ : Fin (n - 2) => c) a (j / 3)) ⊆ {0} := by
      intro x hx; rw [mem_image] at hx; rcases hx with ⟨j, _, rfl⟩; simp [hdz]
    refine le_antisymm ?_ (mVal_nonneg n _ a)
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · have := mem_singleton.mp (himg hx)
      omega
  rw [kVal_eq hn]
  rw [hm 0 (by omega), hm 1 (by omega), hm 2 (by omega)]
  omega

-- Counting the (3, 1, 1) bucket: k u0 = 1 and the other two = 0
noncomputable def oneThreeCount (n : ℕ) (u0 : Fin 3) : ℕ :=
  ((ValidTriple n).filter fun r =>
    kVal n (r u0) = 1 ∧ ∀ u : Fin 3, u ≠ u0 → kVal n (r u) = 0).card

-- Active columns in residue class aCol
def colRes (n aCol : ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n => j.1 % 3 = aCol

lemma colRes_card (n aCol : ℕ) : (colRes n aCol).card = qCnt n aCol := by
  dsimp [colRes, qCnt]
  refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj; exact mem_filter.mpr ⟨mem_range.mpr j.2, hj⟩
  · intro j _ j' _ hjj'; exact Fin.ext hjj'
  · intro j hj; rw [mem_filter, mem_range] at hj; exact ⟨⟨j, hj.1⟩, mem_filter.mpr ⟨mem_univ _, hj.2⟩, rfl⟩

-- Unique index in [j, j+1, j+2] with residue aCol mod 3
def hitIdx (n aCol j : ℕ) (hj : j + 2 < n) : Fin n :=
  if h0 : j % 3 = aCol then ⟨j, by omega⟩
  else if h1 : (j + 1) % 3 = aCol then ⟨j + 1, by omega⟩
  else ⟨j + 2, by omega⟩

lemma hitIdx_prop {n aCol j : ℕ} (ha : aCol < 3) (hj : j + 2 < n) :
    (hitIdx n aCol j hj).1 % 3 = aCol ∧
    j ≤ (hitIdx n aCol j hj).1 ∧ (hitIdx n aCol j hj).1 ≤ j + 2 := by
  dsimp [hitIdx]
  split_ifs with h0 h1 <;> dsimp only
  · exact ⟨h0, le_rfl, by omega⟩
  · exact ⟨h1, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

lemma hitIdx_unique {n aCol j : ℕ} (ha : aCol < 3) (hj : j + 2 < n) {k : Fin n}
    (hk1 : k.1 % 3 = aCol) (hk2 : j ≤ k.1) (hk3 : k.1 ≤ j + 2) :
    k = hitIdx n aCol j hj := by
  have hp := hitIdx_prop ha hj
  ext
  omega

-- Bijection for (k 0 = 1, k 1 = 0, k 2 = 0)
def ValidChoice (n aCol : ℕ) : Finset (Fin n → Fin 3) :=
  (Fintype.piFinset fun _ => univ).filter fun g =>
    (∀ j : Fin n, j.1 % 3 ≠ aCol → g j = 0) ∧
    (∃ j ∈ colRes n aCol, g j ≠ 0) ∧
    (∃ j ∈ colRes n aCol, g j ≠ 1) ∧
    (∃ j ∈ colRes n aCol, g j ≠ 2)

lemma validChoice_card {n aCol : ℕ} (_ha : aCol < 3) :
    (ValidChoice n aCol).card = 3 ^ qCnt n aCol - 3 := by
  let S : Finset (Fin n → Fin 3) :=
    (Fintype.piFinset fun _ => univ).filter fun g => ∀ j : Fin n, j.1 % 3 ≠ aCol → g j = 0
  have hScard : S.card = 3 ^ qCnt n aCol := by
    have hbij : S.card = (Fintype.piFinset fun _ : colRes n aCol => (univ : Finset (Fin 3))).card := by
      refine Finset.card_bij (fun g _ j => g j.1) ?_ ?_ ?_
      · intro g _; exact Fintype.mem_piFinset.mpr fun _ => mem_univ _
      · intro g hg g' hg' hgg'
        rw [mem_filter] at hg hg'
        funext j
        by_cases hj : j.1 % 3 = aCol
        · exact congrFun hgg' ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        · rw [hg.2 j hj, hg'.2 j hj]
      · intro h _
        refine ⟨fun j => if hj : j.1 % 3 = aCol then h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩ else 0,
          mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_univ _, fun j hj => dif_neg hj⟩, ?_⟩
        funext j
        have hj : j.1.1 % 3 = aCol := (mem_filter.mp j.2).2
        simp [hj]
    rw [hbij, Fintype.card_piFinset, prod_const, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_coe, colRes_card]
  let constG (c : Fin 3) : Fin n → Fin 3 := fun j => if j.1 % 3 = aCol then c else 0
  by_cases hne : (colRes n aCol).Nonempty
  · have hconsts : ∀ c : Fin 3, constG c ∈ S := fun c =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_univ _, fun j hj => if_neg hj⟩
    have hconst_inj : Function.Injective constG := by
      intro c c' hcc'
      rcases hne with ⟨j, hj⟩
      have h1 := congrFun hcc' j
      have hjm := (mem_filter.mp hj).2
      simp [constG, hjm] at h1
      exact h1
    have hdiff : ValidChoice n aCol = S \ ({constG 0, constG 1, constG 2} : Finset _) := by
      ext g
      rw [ValidChoice, mem_sdiff, mem_filter, mem_filter]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨hg1, hg2, ⟨j0, hj0, hg0⟩, ⟨j1, hj1, hg1'⟩, ⟨j2, hj2, hg2'⟩⟩
        refine ⟨⟨hg1, hg2⟩, ?_⟩
        rintro (rfl | rfl | rfl)
        · apply hg0; dsimp [constG]; rw [if_pos (mem_filter.mp hj0).2]
        · apply hg1'; dsimp [constG]; rw [if_pos (mem_filter.mp hj1).2]
        · apply hg2'; dsimp [constG]; rw [if_pos (mem_filter.mp hj2).2]
      · rintro ⟨⟨hg1, hg2⟩, hnc⟩
        refine ⟨hg1, hg2, ?_, ?_, ?_⟩
        · by_contra h0
          push Not at h0
          apply hnc; left; funext j
          by_cases hj : j.1 % 3 = aCol
          · exact (h0 j (mem_filter.mpr ⟨mem_univ _, hj⟩)).trans (by simp [constG])
          · exact (hg2 j hj).trans (by simp [constG])
        · by_contra h1
          push Not at h1
          apply hnc; right; left; funext j
          by_cases hj : j.1 % 3 = aCol
          · exact (h1 j (mem_filter.mpr ⟨mem_univ _, hj⟩)).trans (by simp [constG, hj])
          · exact (hg2 j hj).trans (by simp [constG, hj])
        · by_contra h2
          push Not at h2
          apply hnc; right; right; funext j
          by_cases hj : j.1 % 3 = aCol
          · exact (h2 j (mem_filter.mpr ⟨mem_univ _, hj⟩)).trans (by simp [constG, hj])
          · exact (hg2 j hj).trans (by simp [constG, hj])
    have hsub : ({constG 0, constG 1, constG 2} : Finset _) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hconsts _
    have h3 : ({constG 0, constG 1, constG 2} : Finset _).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · intro h; simp [hconst_inj.eq_iff] at h
      · intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> exact absurd (hconst_inj h) (by decide)
    rw [hdiff, card_sdiff_of_subset hsub, hScard, h3]
  · have hq0 : qCnt n aCol = 0 := by
      rw [← colRes_card, card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    have hvc : ValidChoice n aCol = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro g hg
      rw [ValidChoice, mem_filter] at hg
      rcases hg.2.2.1 with ⟨j, hj, _⟩
      exact hne ⟨j, hj⟩
    rw [hvc, hq0, card_empty, pow_zero]
    rfl

lemma oneThreeCount_zero {n : ℕ} (hn : 3 ≤ n) :
    oneThreeCount n 0 = (3 ^ qCnt n 0 - 3) + (3 ^ qCnt n 1 - 3) + (3 ^ qCnt n 2 - 3) := by
  let B : Finset (Fin 3 → Fin (n - 2) → ℕ) :=
    (ValidTriple n).filter fun r => kVal n (r 0) = 1 ∧ ∀ u : Fin 3, u ≠ 0 → kVal n (r u) = 0
  change B.card = _
  let activeOf (r : Fin 3 → Fin (n - 2) → ℕ) : Fin 3 :=
    if xMin n (r 0) 0 + xMin n (r 1) 0 + xMin n (r 2) 0 = 1 then 0
    else if xMin n (r 0) 1 + xMin n (r 1) 1 + xMin n (r 2) 1 = 1 then 1
    else 2
  let buildR (aCol : Fin 3) (g : Fin n → Fin 3) : Fin 3 → Fin (n - 2) → ℕ := fun u j =>
    let k := hitIdx n aCol.1 j.1 (by omega)
    if u = 0 then (if g k = 0 then 2 else 1)
    else if u = 1 then (if g k = 1 then 1 else 0)
    else (if g k = 2 then 1 else 0)
  have hbuild_mem : ∀ aCol : Fin 3, ∀ g ∈ ValidChoice n aCol.1, buildR aCol g ∈ B := by
    intro aCol g hg
    rw [ValidChoice, mem_filter] at hg
    rcases hg with ⟨_, hg_supp, ⟨j0, hj0, hg0⟩, ⟨j1, hj1, hg1⟩, ⟨j2, hj2, hg2⟩⟩
    let x0 : Fin n → ℕ := fun j => if g j = 0 ∧ j.1 % 3 = aCol.1 then 1 else 0
    let x1 : Fin n → ℕ := fun j => if g j = 1 ∧ j.1 % 3 = aCol.1 then 1 else 0
    let x2 : Fin n → ℕ := fun j => if g j = 2 ∧ j.1 % 3 = aCol.1 then 1 else 0
    have hwin_sum : ∀ (x : Fin n → ℕ) (c : Fin 3) (j : ℕ) (hj : j + 3 ≤ n),
        (∀ i : Fin n, x i = if g i = c ∧ i.1 % 3 = aCol.1 then 1 else 0) →
        x ⟨j, by omega⟩ + x ⟨j + 1, by omega⟩ + x ⟨j + 2, by omega⟩ =
          if g (hitIdx n aCol.1 j (by omega)) = c then 1 else 0 := by
      intro x c j hj hx
      have hj2 : j + 2 < n := by omega
      have hp := hitIdx_prop aCol.2 hj2
      let idx := hitIdx n aCol.1 j hj2
      rw [hx ⟨j, by omega⟩, hx ⟨j + 1, by omega⟩, hx ⟨j + 2, by omega⟩]
      rcases (by omega : idx.1 = j ∨ idx.1 = j + 1 ∨ idx.1 = j + 2) with h | h | h
      · have m0 : j % 3 = aCol.1 := by rw [← h]; exact hp.1
        have m1 : (j + 1) % 3 ≠ aCol.1 := by omega
        have m2 : (j + 2) % 3 ≠ aCol.1 := by omega
        have hk : (⟨j, by omega⟩ : Fin n) = hitIdx n aCol.1 j (by omega) := Fin.ext h.symm
        simp [m0, m1, m2, hk]
      · have m1 : (j + 1) % 3 = aCol.1 := by rw [← h]; exact hp.1
        have m0 : j % 3 ≠ aCol.1 := by omega
        have m2 : (j + 2) % 3 ≠ aCol.1 := by omega
        have hk : (⟨j + 1, by omega⟩ : Fin n) = hitIdx n aCol.1 j (by omega) := Fin.ext h.symm
        simp [m0, m1, m2, hk]
      · have m2 : (j + 2) % 3 = aCol.1 := by rw [← h]; exact hp.1
        have m0 : j % 3 ≠ aCol.1 := by omega
        have m1 : (j + 1) % 3 ≠ aCol.1 := by omega
        have hk : (⟨j + 2, by omega⟩ : Fin n) = hitIdx n aCol.1 j (by omega) := Fin.ext h.symm
        simp [m0, m1, m2, hk]
    have h0_mem : ∀ a : Fin 3, (fun j : Fin n => x0 j + if j.1 % 3 = a.1 then 1 else 0) ∈
        GoodRowFin n (buildR aCol g 0) := by
      intro a
      rw [GoodRowFin, mem_filter, Fintype.mem_piFinset]
      have hws : ∀ j (hj : j + 3 ≤ n),
          (x0 ⟨j, by omega⟩ + if j % 3 = a.1 then 1 else 0) +
          (x0 ⟨j + 1, by omega⟩ + if (j + 1) % 3 = a.1 then 1 else 0) +
          (x0 ⟨j + 2, by omega⟩ + if (j + 2) % 3 = a.1 then 1 else 0) =
            buildR aCol g 0 ⟨j, by omega⟩ := by
        intro j hj
        have hxs := hwin_sum x0 0 j hj (fun _ => rfl)
        have h1sum : (if j % 3 = a.1 then 1 else 0) + (if (j + 1) % 3 = a.1 then 1 else 0) +
            (if (j + 2) % 3 = a.1 then 1 else 0) = 1 := by
          have ha2 := a.2
          by_cases m0 : j % 3 = a.1 <;> by_cases m1 : (j + 1) % 3 = a.1 <;>
            by_cases m2 : (j + 2) % 3 = a.1 <;> simp [m0, m1, m2] <;> omega
        by_cases hc : g (hitIdx n aCol.1 j (by omega)) = 0 <;>
          simp only [buildR, hc, ↓reduceIte] at hxs ⊢ <;> omega
      refine ⟨fun j => mem_range.mpr ?_, hws⟩
      let tj := min j.1 (n - 3)
      have hws_tj := hws tj (by dsimp [tj]; omega)
      have hbt : buildR aCol g 0 ⟨tj, by dsimp [tj]; omega⟩ ≤ 2 := by
        dsimp [buildR]; split_ifs <;> omega
      have hcases : j.1 = tj ∨ j.1 = tj + 1 ∨ j.1 = tj + 2 := by dsimp [tj]; omega
      rcases hcases with h | h | h
      · have e := congrArg (fun k => x0 k + if k.1 % 3 = a.1 then 1 else 0) (Fin.ext h : j = ⟨tj, by dsimp [tj]; omega⟩)
        dsimp only at e; omega
      · have e := congrArg (fun k => x0 k + if k.1 % 3 = a.1 then 1 else 0) (Fin.ext h : j = ⟨tj + 1, by dsimp [tj]; omega⟩)
        dsimp only at e; omega
      · have e := congrArg (fun k => x0 k + if k.1 % 3 = a.1 then 1 else 0) (Fin.ext h : j = ⟨tj + 2, by dsimp [tj]; omega⟩)
        dsimp only at e; omega
    have h1_mem : x1 ∈ GoodRowFin n (buildR aCol g 1) := by
      rw [GoodRowFin, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => mem_range.mpr (by dsimp [x1]; split_ifs <;> omega), fun j hj => ?_⟩
      simpa [buildR] using hwin_sum x1 1 j hj (fun _ => rfl)
    have h2_mem : x2 ∈ GoodRowFin n (buildR aCol g 2) := by
      rw [GoodRowFin, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j => mem_range.mpr (by dsimp [x2]; split_ifs <;> omega), fun j hj => ?_⟩
      simpa [buildR] using hwin_sum x2 2 j hj (fun _ => rfl)
    have hr_trip : buildR aCol g ∈ ValidTriple n := by
      rw [ValidTriple, TripleSet, mem_filter, mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun u => Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_, fun j => ?_⟩,
        ⟨_, h0_mem 0⟩, ⟨_, h1_mem⟩, ⟨_, h2_mem⟩⟩
      · fin_cases u <;> dsimp [buildR] <;> split_ifs <;> omega
      · dsimp [buildR]; split_ifs <;> omega
    have hle_b : ∀ u j, buildR aCol g u j ≤ 2 := fun u j => by
      fin_cases u <;> dsimp [buildR] <;> split_ifs <;> omega
    have hk_all := validTriple_k_sum_le hn hr_trip
    have hk0_eq : kVal n (buildR aCol g 0) = 1 := by
      have hc0 : 3 ≤ (GoodRowFin n (buildR aCol g 0)).card := by
        have hsub : ({fun j : Fin n => x0 j + if j.1 % 3 = 0 then 1 else 0,
            fun j : Fin n => x0 j + if j.1 % 3 = 1 then 1 else 0,
            fun j : Fin n => x0 j + if j.1 % 3 = 2 then 1 else 0} : Finset _) ⊆
            GoodRowFin n (buildR aCol g 0) := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · simpa using h0_mem 0
          · simpa using h0_mem 1
          · simpa using h0_mem 2
        have hneq01 : (fun j : Fin n => x0 j + if j.1 % 3 = 0 then 1 else 0) ≠
            (fun j : Fin n => x0 j + if j.1 % 3 = 1 then 1 else 0) := by
          intro heq; have := congrFun heq ⟨0, by omega⟩; simp at this
        have hneq02 : (fun j : Fin n => x0 j + if j.1 % 3 = 0 then 1 else 0) ≠
            (fun j : Fin n => x0 j + if j.1 % 3 = 2 then 1 else 0) := by
          intro heq; have := congrFun heq ⟨0, by omega⟩; simp at this
        have hneq12 : (fun j : Fin n => x0 j + if j.1 % 3 = 1 then 1 else 0) ≠
            (fun j : Fin n => x0 j + if j.1 % 3 = 2 then 1 else 0) := by
          intro heq; have := congrFun heq ⟨1, by omega⟩; simp at this
        calc 3 = ({fun j : Fin n => x0 j + if j.1 % 3 = 0 then 1 else 0,
            fun j : Fin n => x0 j + if j.1 % 3 = 1 then 1 else 0,
            fun j : Fin n => x0 j + if j.1 % 3 = 2 then 1 else 0} : Finset _).card := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simpa using hneq12
              · simp [hneq01, hneq02]
          _ ≤ (GoodRowFin n (buildR aCol g 0)).card := card_le_card hsub
      have hcg := card_goodRowFin hn (hle_b 0) hk_all.2.1
      rw [simplex_card_eq (by omega)] at hcg
      have hle_j0 : kVal n (buildR aCol g 0) ≤ 1 := by
        let t0 := min j0.1 (n - 3)
        have ht0 : hitIdx n aCol.1 t0 (by dsimp [t0]; omega) = j0 := by
          symm
          refine hitIdx_unique aCol.2 (by dsimp [t0]; omega) (mem_filter.mp hj0).2
            (by dsimp [t0]; omega) (by dsimp [t0]; omega)
        have hrb : buildR aCol g 0 ⟨t0, by dsimp [t0]; omega⟩ = 1 := by
          dsimp [buildR]
          rw [ht0, if_neg hg0]
        have := kVal_le_s hn hk_all.2.1 ⟨t0, by dsimp [t0]; omega⟩
        omega
      split_ifs at hcg with h0 h1 <;> omega
    have hk1_eq : kVal n (buildR aCol g 1) = 0 := by
      let t1 := min j1.1 (n - 3)
      have ht1 : hitIdx n aCol.1 t1 (by dsimp [t1]; omega) = j1 := by
        symm
        refine hitIdx_unique aCol.2 (by dsimp [t1]; omega) (mem_filter.mp hj1).2
          (by dsimp [t1]; omega) (by dsimp [t1]; omega)
      have hrb : buildR aCol g 1 ⟨t1, by dsimp [t1]; omega⟩ = 0 := by
        dsimp [buildR]
        rw [ht1, if_neg hg1]
      have := kVal_le_s hn hk_all.2.2.1 ⟨t1, by dsimp [t1]; omega⟩
      omega
    have hk2_eq : kVal n (buildR aCol g 2) = 0 := by
      let t2 := min j2.1 (n - 3)
      have ht2 : hitIdx n aCol.1 t2 (by dsimp [t2]; omega) = j2 := by
        symm
        refine hitIdx_unique aCol.2 (by dsimp [t2]; omega) (mem_filter.mp hj2).2
          (by dsimp [t2]; omega) (by dsimp [t2]; omega)
      have hrb : buildR aCol g 2 ⟨t2, by dsimp [t2]; omega⟩ = 0 := by
        dsimp [buildR]
        rw [ht2, if_neg hg2]
      have := kVal_le_s hn hk_all.2.2.2 ⟨t2, by dsimp [t2]; omega⟩
      omega
    rw [mem_filter]
    refine ⟨hr_trip, hk0_eq, fun u hu => ?_⟩
    fin_cases u
    · exact absurd rfl hu
    · exact hk1_eq
    · exact hk2_eq
  -- Now map B -> Sigma aCol : Fin 3, ValidChoice n aCol.1
  let B_part (aCol : Fin 3) : Finset (Fin 3 → Fin (n - 2) → ℕ) :=
    (ValidChoice n aCol.1).image (buildR aCol)
  have hbuild_inj : ∀ aCol : Fin 3, ∀ g ∈ ValidChoice n aCol.1, ∀ g' ∈ ValidChoice n aCol.1,
      buildR aCol g = buildR aCol g' → g = g' := by
    intro aCol g hg g' hg' hrr'
    rw [ValidChoice, mem_filter] at hg hg'
    funext j
    by_cases hj : j.1 % 3 = aCol.1
    · let tj := min j.1 (n - 3)
      have htj : hitIdx n aCol.1 tj (by dsimp [tj]; omega) = j := by
        symm; exact hitIdx_unique aCol.2 (by dsimp [tj]; omega) hj (by dsimp [tj]; omega) (by dsimp [tj]; omega)
      have h0 := congrFun (congrFun hrr' 0) ⟨tj, by dsimp [tj]; omega⟩
      have h1 := congrFun (congrFun hrr' 1) ⟨tj, by dsimp [tj]; omega⟩
      have h2 := congrFun (congrFun hrr' 2) ⟨tj, by dsimp [tj]; omega⟩
      dsimp [buildR] at h0 h1 h2
      rw [htj] at h0 h1 h2
      have hcases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
        fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      rcases hcases3 (g j) with h | h | h <;> rcases hcases3 (g' j) with h' | h' | h' <;> simp_all
    · rw [hg.2.1 j hj, hg'.2.1 j hj]
  have hB_eq : B = (univ : Finset (Fin 3)).biUnion B_part := by
    ext r
    rw [mem_biUnion]
    constructor
    · intro hr
      have hr0 := hr
      rw [mem_filter] at hr
      rcases hr with ⟨hr_trip, hk0, hk_oth⟩
      have hk1 : kVal n (r 1) = 0 := hk_oth 1 (by decide)
      have hk2 : kVal n (r 2) = 0 := hk_oth 2 (by decide)
      let u (j : ℕ) : ℕ := xMin n (r 0) j + xMin n (r 1) j + xMin n (r 2) j
      have hu_win : ∀ j (hj : j + 2 < n), u j + u (j + 1) + u (j + 2) = 1 := by
        intro j hj
        have w0 := xMin_window_const hn (r 0) hj
        have w1 := xMin_window_const hn (r 1) hj
        have w2 := xMin_window_const hn (r 2) hj
        have hr_trip' := hr_trip
        rw [ValidTriple, TripleSet, mem_filter, mem_filter] at hr_trip'
        have hs := hr_trip'.1.2 ⟨j, by omega⟩
        rw [kVal_eq hn] at hk0 hk1 hk2
        dsimp [u]
        omega
      have hu_per : ∀ j < n, u j = u (j % 3) := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_cases hj3 : j < 3
          · rw [Nat.mod_eq_of_lt hj3]
          · have h1 := hu_win (j - 3) (by omega)
            have h2 := hu_win (j - 2) (by omega)
            have e1 : j - 3 + 1 = j - 2 := by omega
            have e2 : j - 3 + 2 = j - 2 + 1 := by omega
            have e3 : j - 2 + 2 = j := by omega
            simp only [e1, e2, e3] at h1 h2
            have hprev := ih (j - 3) (by omega) (by omega)
            rw [show j % 3 = (j - 3) % 3 by omega]
            omega
      have hu012 := hu_win 0 hn
      simp only [zero_add] at hu012
      have hu_cases : (u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0) ∨
          (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1) := by omega
      have hchoose : ∃ aCol : Fin 3, ∀ j < n, u j = if j % 3 = aCol.1 then 1 else 0 := by
        rcases hu_cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · refine ⟨0, fun j hj => ?_⟩
          rw [hu_per j hj]
          rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;> simp [h, a, b, c]
        · refine ⟨1, fun j hj => ?_⟩
          rw [hu_per j hj]
          rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;> simp [h, a, b, c]
        · refine ⟨2, fun j hj => ?_⟩
          rw [hu_per j hj]
          rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;> simp [h, a, b, c]
      rcases hchoose with ⟨aCol, hu_eq⟩
      let g : Fin n → Fin 3 := fun j =>
        if j.1 % 3 ≠ aCol.1 then 0
        else if xMin n (r 0) j.1 = 1 then 0
        else if xMin n (r 1) j.1 = 1 then 1
        else 2
      have hg_mem : g ∈ ValidChoice n aCol.1 := by
        rw [ValidChoice, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun _ => mem_univ _, fun j hj => by simp [g, hj], ?_, ?_, ?_⟩
        · rcases xMin_zero_mod hn (r 0) aCol.2 with ⟨j, hj, hmod, hxz⟩
          refine ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hmod⟩, ?_⟩
          have hu1 := hu_eq j hj
          rw [if_pos hmod] at hu1
          dsimp [u] at hu1
          dsimp [g]
          rw [if_neg (not_not.mpr hmod), if_neg (by omega)]
          split_ifs <;> decide
        · rcases xMin_zero_mod hn (r 1) aCol.2 with ⟨j, hj, hmod, hxz⟩
          refine ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hmod⟩, ?_⟩
          have hu1 := hu_eq j hj
          rw [if_pos hmod] at hu1
          dsimp [u] at hu1
          dsimp [g]
          rw [if_neg (not_not.mpr hmod)]
          split_ifs with h0 h1 <;> first | decide | omega
        · rcases xMin_zero_mod hn (r 2) aCol.2 with ⟨j, hj, hmod, hxz⟩
          refine ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hmod⟩, ?_⟩
          have hu1 := hu_eq j hj
          rw [if_pos hmod] at hu1
          dsimp [u] at hu1
          dsimp [g]
          rw [if_neg (not_not.mpr hmod)]
          split_ifs with h0 h1 <;> first | decide | omega
      refine ⟨aCol, mem_univ _, mem_image.mpr ⟨g, hg_mem, ?_⟩⟩
      ext v j
      let k := hitIdx n aCol.1 j.1 (by omega)
      have hp := hitIdx_prop aCol.2 (by omega : j.1 + 2 < n)
      have huk := hu_eq k.1 k.2
      rw [if_pos hp.1] at huk
      have hzero_other : ∀ i : ℕ, i < n → i ≠ k.1 → j.1 ≤ i → i ≤ j.1 + 2 →
          xMin n (r 0) i = 0 ∧ xMin n (r 1) i = 0 ∧ xMin n (r 2) i = 0 := by
        intro i hi hne hlo hhi
        have him : i % 3 ≠ aCol.1 := fun h => hne (congrArg Fin.val
          (hitIdx_unique aCol.2 (by omega : j.1 + 2 < n) (k := ⟨i, hi⟩) h hlo hhi))
        have hui := hu_eq i hi
        rw [if_neg him] at hui
        dsimp [u] at hui
        omega
      have w0 := xMin_window_const hn (r 0) (by omega : j.1 + 2 < n)
      have w1 := xMin_window_const hn (r 1) (by omega : j.1 + 2 < n)
      have w2 := xMin_window_const hn (r 2) (by omega : j.1 + 2 < n)
      simp only [Fin.eta] at w0 w1 w2
      rw [kVal_eq hn] at hk0 hk1 hk2
      have hx_sum : ∀ v0 : Fin 3,
          xMin n (r v0) j.1 + xMin n (r v0) (j.1 + 1) + xMin n (r v0) (j.1 + 2) = xMin n (r v0) k.1 := by
        intro v0
        rcases (by omega : k.1 = j.1 ∨ k.1 = j.1 + 1 ∨ k.1 = j.1 + 2) with hk_eq | hk_eq | hk_eq
        · have hz1 := hzero_other (j.1 + 1) (by omega) (by omega) (by omega) (by omega)
          have hz2 := hzero_other (j.1 + 2) (by omega) (by omega) (by omega) (by omega)
          rw [hk_eq]; fin_cases v0 <;> simp_all
        · have hz0 := hzero_other j.1 (by omega) (by omega) le_rfl (by omega)
          have hz2 := hzero_other (j.1 + 2) (by omega) (by omega) (by omega) (by omega)
          rw [hk_eq]; fin_cases v0 <;> simp_all
        · have hz0 := hzero_other j.1 (by omega) (by omega) le_rfl (by omega)
          have hz1 := hzero_other (j.1 + 1) (by omega) (by omega) (by omega) (by omega)
          rw [hk_eq]; fin_cases v0 <;> simp_all
      have hx0 := hx_sum 0
      have hx1 := hx_sum 1
      have hx2 := hx_sum 2
      have hgk : g (hitIdx n aCol.1 j.1 (by omega)) =
          if xMin n (r 0) k.1 = 1 then 0 else if xMin n (r 1) k.1 = 1 then 1 else 2 := by
        dsimp [g, k]; rw [if_neg (not_not.mpr hp.1)]
      dsimp [u] at huk
      have f0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      have f1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      have f2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      by_cases hx0_1 : xMin n (r 0) k.1 = 1 <;> by_cases hx1_1 : xMin n (r 1) k.1 = 1
      · simp only [hx0_1, ↓reduceIte] at hgk
        fin_cases v <;> dsimp only <;> simp [f0, f1, f2, buildR, hgk] <;> omega
      · simp only [hx0_1, ↓reduceIte] at hgk
        fin_cases v <;> dsimp only <;> simp [f0, f1, f2, buildR, hgk] <;> omega
      · simp only [hx0_1, hx1_1, ↓reduceIte] at hgk
        fin_cases v <;> dsimp only <;> simp [f0, f1, f2, buildR, hgk] <;> omega
      · simp only [hx0_1, hx1_1, ↓reduceIte] at hgk
        fin_cases v <;> dsimp only <;> simp [f0, f1, f2, buildR, hgk] <;> omega
    · rintro ⟨aCol, _, hrB⟩
      rw [mem_image] at hrB
      rcases hrB with ⟨g, hg, rfl⟩
      exact hbuild_mem aCol g hg
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 3)) B_part := by
    intro a1 _ a2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mem_image] at hr1 hr2
    rcases hr1 with ⟨g1, hg1, rfl⟩
    rcases hr2 with ⟨g2, hg2, hrr⟩
    have hex : ∃ p, ∃ (hp : p + 3 < n), p % 3 = a1.1 ∧
        g1 ⟨p, by omega⟩ ≠ g1 ⟨p + 3, by omega⟩ := by
      by_contra hcon
      push Not at hcon
      have hconst : ∀ j (hj : j < n), j % 3 = a1.1 →
          g1 ⟨j, hj⟩ = g1 ⟨a1.1, lt_of_lt_of_le a1.2 hn⟩ := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj hjm
          by_cases hj3 : j < 3
          · have : j = a1.1 := by rw [← hjm, Nat.mod_eq_of_lt hj3]
            congr 1; exact Fin.ext this
          · have hstep := hcon (j - 3) (by omega) (by omega)
            have hid : (j - 3) + 3 = j := by omega
            have h1 : g1 ⟨j - 3, by omega⟩ = g1 ⟨j, hj⟩ := by
              convert hstep using 2; exact Fin.ext hid.symm
            exact h1.symm.trans (ih (j - 3) (by omega) (by omega) (by omega))
      rw [ValidChoice, mem_filter] at hg1
      rcases hg1.2.2 with ⟨⟨j0, hj0, hne0⟩, ⟨j1, hj1, hne1⟩, ⟨j2, hj2, hne2⟩⟩
      have ha1_2 := a1.2
      have hcases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
        fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      rcases hcases3 (g1 ⟨a1.1, lt_of_lt_of_le a1.2 hn⟩) with hgv | hgv | hgv
      · exact hne0 (hconst j0.1 j0.2 (mem_filter.mp hj0).2 |>.trans hgv)
      · exact hne1 (hconst j1.1 j1.2 (mem_filter.mp hj1).2 |>.trans hgv)
      · exact hne2 (hconst j2.1 j2.2 (mem_filter.mp hj2).2 |>.trans hgv)
    rcases hex with ⟨p, hp, hpm, hpneq⟩
    have hk1_0 : hitIdx n a1.1 p (by omega) = ⟨p, by omega⟩ := by
      dsimp [hitIdx]; rw [dif_pos hpm]
    have hk1_1 : hitIdx n a1.1 (p + 1) (by omega) = ⟨p + 3, by omega⟩ := by
      dsimp [hitIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hk2_eq : hitIdx n a2.1 p (by omega) = hitIdx n a2.1 (p + 1) (by omega) := by
      have hp2 := hitIdx_prop a2.2 (by omega : p + 2 < n)
      have hne_p : (hitIdx n a2.1 p (by omega)).1 ≠ p := by
        intro heq; apply hne; ext; rw [← hp2.1, heq, hpm]
      exact hitIdx_unique a2.2 (by omega) hp2.1 (by omega) (by omega)
    have heq_u : ∀ u : Fin 3,
        buildR a1 g1 u ⟨p, by omega⟩ = buildR a1 g1 u ⟨p + 1, by omega⟩ := by
      intro u
      have e1 := congrFun (congrFun hrr u) ⟨p, by omega⟩
      have e2 := congrFun (congrFun hrr u) ⟨p + 1, by omega⟩
      have e3 : buildR a2 g2 u ⟨p, by omega⟩ = buildR a2 g2 u ⟨p + 1, by omega⟩ := by
        dsimp [buildR]; rw [hk2_eq]
      exact e1.symm.trans (e3.trans e2)
    have h0 := heq_u 0; have h1 := heq_u 1
    dsimp [buildR] at h0 h1
    rw [hk1_0, hk1_1] at h0 h1
    have hcases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by
      fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    rcases hcases3 (g1 ⟨p, by omega⟩) with g1a | g1a | g1a <;>
      rcases hcases3 (g1 ⟨p + 3, by omega⟩) with g1b | g1b | g1b
    · exact hpneq (g1a.trans g1b.symm)
    · rw [g1a, g1b] at h0; exact absurd h0 (by decide)
    · rw [g1a, g1b] at h0; exact absurd h0 (by decide)
    · rw [g1a, g1b] at h0; exact absurd h0 (by decide)
    · exact hpneq (g1a.trans g1b.symm)
    · rw [g1a, g1b] at h1; exact absurd h1 (by decide)
    · rw [g1a, g1b] at h0; exact absurd h0 (by decide)
    · rw [g1a, g1b] at h1; exact absurd h1 (by decide)
    · exact hpneq (g1a.trans g1b.symm)
  rw [hB_eq, card_biUnion hdisj]
  have hpart_card : ∀ aCol : Fin 3, (B_part aCol).card = 3 ^ qCnt n aCol.1 - 3 := by
    intro aCol
    dsimp [B_part]
    rw [card_image_of_injOn (fun g hg g' hg' h => hbuild_inj aCol g hg g' hg' h)]
    exact validChoice_card aCol.2
  rw [sum_congr rfl fun aCol _ => hpart_card aCol, Fin.sum_univ_three]
  rfl

-- Symmetry between u0 = 0, 1, 2 by cyclic shift on Fin 3
def rot3 {n : ℕ} (r : Fin 3 → Fin (n - 2) → ℕ) : Fin 3 → Fin (n - 2) → ℕ :=
  fun u => if u = 0 then r 1 else if u = 1 then r 2 else r 0

lemma oneThreeCount_rot {n : ℕ} (_hn : 3 ≤ n) :
    oneThreeCount n 1 = oneThreeCount n 0 ∧ oneThreeCount n 2 = oneThreeCount n 0 := by
  have hrot_mem : ∀ r ∈ ValidTriple n, rot3 r ∈ ValidTriple n := by
    intro r hr
    rw [ValidTriple, TripleSet, mem_filter, mem_filter, Fintype.mem_piFinset] at hr ⊢
    refine ⟨⟨fun u => Fintype.mem_piFinset.mpr fun j => ?_, fun j => ?_⟩, ?_, ?_, ?_⟩
    · fin_cases u <;> simp [rot3] <;> exact mem_range.mp (Fintype.mem_piFinset.mp (hr.1.1 _) j)
    · have := hr.1.2 j; simp [rot3]; omega
    · simpa [rot3] using hr.2.2.1
    · simpa [rot3] using hr.2.2.2
    · simpa [rot3] using hr.2.1
  have hrot_inj : Function.Injective (rot3 (n := n)) := by
    intro r r' hrr'
    ext u j
    fin_cases u
    · simpa [rot3] using congrFun (congrFun hrr' 2) j
    · simpa [rot3] using congrFun (congrFun hrr' 0) j
    · simpa [rot3] using congrFun (congrFun hrr' 1) j
  have f0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have f1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have f2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  have hc10 : oneThreeCount n 1 = oneThreeCount n 0 := by
    dsimp [oneThreeCount]
    refine Finset.card_bij (fun r _ => rot3 r) ?_ (fun r _ r' _ h => hrot_inj h) ?_
    · intro r hr
      rw [mem_filter] at hr ⊢
      refine ⟨hrot_mem r hr.1, ?_, fun u hu => ?_⟩
      · simpa [rot3] using hr.2.1
      · fin_cases u <;> dsimp only at hu <;> simp only [f0, f1, f2] at hu
        · simp at hu
        · simp [rot3]; exact hr.2.2 2 (by decide)
        · simp [rot3]; exact hr.2.2 0 (by decide)
    · intro r hr
      rw [mem_filter] at hr
      refine ⟨rot3 (rot3 r), mem_filter.mpr ⟨hrot_mem _ (hrot_mem r hr.1), ?_, fun u hu => ?_⟩, ?_⟩
      · simpa [rot3] using hr.2.1
      · fin_cases u <;> dsimp only at hu <;> simp only [f0, f1, f2] at hu
        · simp [rot3]; exact hr.2.2 2 (by decide)
        · simp at hu
        · simp [rot3]; exact hr.2.2 1 (by decide)
      · ext u j; fin_cases u <;> simp [rot3]
  have hc20 : oneThreeCount n 2 = oneThreeCount n 0 := by
    dsimp [oneThreeCount]
    refine Finset.card_bij (fun r _ => rot3 (rot3 r)) ?_ (fun r _ r' _ h => hrot_inj (hrot_inj h)) ?_
    · intro r hr
      rw [mem_filter] at hr ⊢
      refine ⟨hrot_mem _ (hrot_mem r hr.1), ?_, fun u hu => ?_⟩
      · simpa [rot3] using hr.2.1
      · fin_cases u <;> dsimp only at hu <;> simp only [f0, f1, f2] at hu
        · simp at hu
        · simp [rot3]; exact hr.2.2 0 (by decide)
        · simp [rot3]; exact hr.2.2 1 (by decide)
    · intro r hr
      rw [mem_filter] at hr
      refine ⟨rot3 r, mem_filter.mpr ⟨hrot_mem r hr.1, ?_, fun u hu => ?_⟩, ?_⟩
      · simpa [rot3] using hr.2.1
      · fin_cases u <;> dsimp only at hu <;> simp only [f0, f1, f2] at hu
        · simp [rot3]; exact hr.2.2 1 (by decide)
        · simp [rot3]; exact hr.2.2 2 (by decide)
        · simp at hu
      · ext u j; fin_cases u <;> simp [rot3]
  exact ⟨hc10, hc20⟩

-- Assemble exact formula for (GoodRect n n).card when n >= 3
lemma goodRect_diag_formula {n : ℕ} (hn : 3 ≤ n) :
    (GoodRect n n).card =
      2 * (6 ^ qCnt n 0 + 6 ^ qCnt n 1 + 6 ^ qCnt n 2) +
      2 * (3 ^ (qCnt n 0 + qCnt n 1) + 3 ^ (qCnt n 0 + qCnt n 2) + 3 ^ (qCnt n 1 + qCnt n 2)) +
      (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ^ 2 -
      18 * (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) + 36 := by
  let w (m : ℕ) (r : Fin 3 → Fin (n - 2) → ℕ) : ℕ :=
    (GoodRowFin n (r 0)).card ^ qCnt m 0 *
    (GoodRowFin n (r 1)).card ^ qCnt m 1 *
    (GoodRowFin n (r 2)).card ^ qCnt m 2
  have hfn : (GoodRect n n).card = ∑ r ∈ ValidTriple n, w n r := by
    rw [goodRect_card_eq_sum hn hn, tripleSet_sum_eq_valid n hn hn]
  have hf3 : (GoodRect 3 n).card = ∑ r ∈ ValidTriple n, w 3 r := by
    rw [goodRect_card_eq_sum le_rfl hn, tripleSet_sum_eq_valid 3 le_rfl hn]
  let c200 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 0 then 2 else 0
  let c020 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 1 then 2 else 0
  let c002 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 2 then 2 else 0
  let c110 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 2 then 0 else 1
  let c101 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 1 then 0 else 1
  let c011 : Fin 3 → Fin (n - 2) → ℕ := fun u _ => if u = 0 then 0 else 1
  let B6 : Finset _ := {c200, c020, c002}
  let B33 : Finset _ := {c110, c101, c011}
  let B3_0 := (ValidTriple n).filter fun r => kVal n (r 0) = 1 ∧ kVal n (r 1) = 0 ∧ kVal n (r 2) = 0
  let B3_1 := (ValidTriple n).filter fun r => kVal n (r 0) = 0 ∧ kVal n (r 1) = 1 ∧ kVal n (r 2) = 0
  let B3_2 := (ValidTriple n).filter fun r => kVal n (r 0) = 0 ∧ kVal n (r 1) = 0 ∧ kVal n (r 2) = 1
  let B1 := (ValidTriple n).filter fun r => kVal n (r 0) = 0 ∧ kVal n (r 1) = 0 ∧ kVal n (r 2) = 0
  have hmem_const : ∀ a b c : ℕ, a ≤ 2 → b ≤ 2 → c ≤ 2 → a + b + c = 2 →
      (fun u : Fin 3 => fun _ : Fin (n - 2) => if u = 0 then a else if u = 1 then b else c) ∈
        ValidTriple n := by
    intro a b c ha hb hc habc
    rw [ValidTriple, TripleSet, mem_filter, mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨fun u => Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (by fin_cases u <;> simp <;> omega),
      fun _ => habc⟩, ?_, ?_, ?_⟩
    · exact ⟨_, const_seq_mem_goodRow hn a ha⟩
    · exact ⟨_, const_seq_mem_goodRow hn b hb⟩
    · exact ⟨_, const_seq_mem_goodRow hn c hc⟩
  have hc_mem : c200 ∈ ValidTriple n ∧ c020 ∈ ValidTriple n ∧ c002 ∈ ValidTriple n ∧
      c110 ∈ ValidTriple n ∧ c101 ∈ ValidTriple n ∧ c011 ∈ ValidTriple n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hmem_const 2 0 0 le_rfl (by omega) (by omega) (by omega) using 1; funext u _; fin_cases u <;> rfl
    · convert hmem_const 0 2 0 (by omega) le_rfl (by omega) (by omega) using 1; funext u _; fin_cases u <;> rfl
    · convert hmem_const 0 0 2 (by omega) (by omega) le_rfl (by omega) using 1; funext u _; fin_cases u <;> rfl
    · convert hmem_const 1 1 0 (by omega) (by omega) (by omega) (by omega) using 1; funext u _; fin_cases u <;> rfl
    · convert hmem_const 1 0 1 (by omega) (by omega) (by omega) (by omega) using 1; funext u _; fin_cases u <;> rfl
    · convert hmem_const 0 1 1 (by omega) (by omega) (by omega) (by omega) using 1; funext u _; fin_cases u <;> rfl
  have hpart : ∀ r ∈ ValidTriple n,
      r ∈ B6 ∨ r ∈ B33 ∨ r ∈ B3_0 ∨ r ∈ B3_1 ∨ r ∈ B3_2 ∨ r ∈ B1 := by
    intro r hr
    have hk := validTriple_k_sum_le hn hr
    have h0 : kVal n (r 0) = 0 ∨ kVal n (r 0) = 1 ∨ kVal n (r 0) = 2 := by omega
    have h1 : kVal n (r 1) = 0 ∨ kVal n (r 1) = 1 ∨ kVal n (r 1) = 2 := by omega
    have h2 : kVal n (r 2) = 0 ∨ kVal n (r 2) = 1 ∨ kVal n (r 2) = 2 := by omega
    rcases h0 with k0 | k0 | k0 <;> rcases h1 with k1 | k1 | k1 <;> rcases h2 with k2 | k2 | k2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨hr, k0, k1, k2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hr, k0, k1, k2⟩)))))
    · left
      have ha := validTriple_k_two_iff hn hr (u := 2) k2
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B6]; simp only [mem_insert, mem_singleton]
      right; right; ext u j; fin_cases u
      · have := ha j; have := hss j; simp [c002]; omega
      · have := ha j; have := hss j; simp [c002]; omega
      · exact ha j
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hr, k0, k1, k2⟩))))
    · right; left
      have ha := validTriple_two_k_one_iff hn hr (u := 1) (v := 2) (by decide) k1 k2
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B33]; simp only [mem_insert, mem_singleton]
      right; right; ext u j; fin_cases u
      · have := (ha j).1; have := (ha j).2; have := hss j; simp [c011]; omega
      · exact (ha j).1
      · exact (ha j).2
    · omega
    · left
      have ha := validTriple_k_two_iff hn hr (u := 1) k1
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B6]; simp only [mem_insert, mem_singleton]
      right; left; ext u j; fin_cases u
      · have := ha j; have := hss j; simp [c020]; omega
      · exact ha j
      · have := ha j; have := hss j; simp [c020]; omega
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hr, k0, k1, k2⟩)))
    · right; left
      have ha := validTriple_two_k_one_iff hn hr (u := 0) (v := 2) (by decide) k0 k2
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B33]; simp only [mem_insert, mem_singleton]
      right; left; ext u j; fin_cases u
      · exact (ha j).1
      · have := (ha j).1; have := (ha j).2; have := hss j; simp [c101]; omega
      · exact (ha j).2
    · omega
    · right; left
      have ha := validTriple_two_k_one_iff hn hr (u := 0) (v := 1) (by decide) k0 k1
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B33]; simp only [mem_insert, mem_singleton]
      left; ext u j; fin_cases u
      · exact (ha j).1
      · exact (ha j).2
      · have := (ha j).1; have := (ha j).2; have := hss j; simp [c110]; omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · left
      have ha := validTriple_k_two_iff hn hr (u := 0) k0
      have hss := (mem_filter.mp (mem_filter.mp hr).1).2
      dsimp [B6]; simp only [mem_insert, mem_singleton]
      left; ext u j; fin_cases u
      · exact ha j
      · have := ha j; have := hss j; simp [c200]; omega
      · have := ha j; have := hss j; simp [c200]; omega
    all_goals omega
  have hB_cards : ∀ r ∈ B6, kVal n (r 0) + kVal n (r 1) + kVal n (r 2) = 2 := by
    intro r hr
    simp only [B6, mem_insert, mem_singleton] at hr
    have h0 := const_seq_kVal hn 2; have h1 := const_seq_kVal hn 0
    rcases hr with rfl | rfl | rfl
    · simp [c200, h0, h1]
    · simp [c020, h0, h1]
    · simp [c002, h0, h1]
  have hB33_cards : ∀ r ∈ B33, (kVal n (r 0) = 1 ∧ kVal n (r 1) = 1 ∧ kVal n (r 2) = 0) ∨
      (kVal n (r 0) = 1 ∧ kVal n (r 1) = 0 ∧ kVal n (r 2) = 1) ∨
      (kVal n (r 0) = 0 ∧ kVal n (r 1) = 1 ∧ kVal n (r 2) = 1) := by
    intro r hr
    simp only [B33, mem_insert, mem_singleton] at hr
    have hk1 := const_seq_kVal hn 1
    have hk0 := const_seq_kVal hn 0
    rcases hr with rfl | rfl | rfl
    · left; simp [c110, hk1, hk0]
    · right; left; simp [c101, hk1, hk0]
    · right; right; simp [c011, hk1, hk0]
  have hsplit_sum : ∀ m : ℕ,
      (∑ r ∈ ValidTriple n, w m r) =
        (∑ r ∈ B6, w m r) + (∑ r ∈ B33, w m r) +
        (∑ r ∈ B3_0, w m r) + (∑ r ∈ B3_1, w m r) + (∑ r ∈ B3_2, w m r) +
        (∑ r ∈ B1, w m r) := by
    intro m
    have hVT : ValidTriple n = B6 ∪ B33 ∪ B3_0 ∪ B3_1 ∪ B3_2 ∪ B1 := by
      ext r
      constructor
      · intro hr; rcases hpart r hr with h | h | h | h | h | h <;> simp [h]
      · intro h
        simp only [mem_union, B6, B33, mem_insert, mem_singleton] at h
        rcases h with (((((rfl | rfl | rfl) | (rfl | rfl | rfl)) | h) | h) | h) | h
        · exact hc_mem.1
        · exact hc_mem.2.1
        · exact hc_mem.2.2.1
        · exact hc_mem.2.2.2.1
        · exact hc_mem.2.2.2.2.1
        · exact hc_mem.2.2.2.2.2
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
    rw [hVT]
    have hd5 : Disjoint (B6 ∪ B33 ∪ B3_0 ∪ B3_1 ∪ B3_2) B1 := by
      rw [disjoint_left]; intro r hr1 hr2
      have h2 := (mem_filter.mp hr2).2
      simp only [mem_union] at hr1
      rcases hr1 with ((((h | h) | h) | h) | h)
      · have := hB_cards r h; omega
      · rcases hB33_cards r h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> omega
      · have := (mem_filter.mp h).2; omega
      · have := (mem_filter.mp h).2; omega
      · have := (mem_filter.mp h).2; omega
    have hd4 : Disjoint (B6 ∪ B33 ∪ B3_0 ∪ B3_1) B3_2 := by
      rw [disjoint_left]; intro r hr1 hr2
      have h2 := (mem_filter.mp hr2).2
      simp only [mem_union] at hr1
      rcases hr1 with (((h | h) | h) | h)
      · simp only [B6, mem_insert, mem_singleton] at h
        have hkk := const_seq_kVal hn 2
        rcases h with rfl | rfl | rfl <;> [ (have : kVal n (c200 0) = 2 := by simpa [c200] using hkk);
          (have : kVal n (c020 1) = 2 := by simpa [c020] using hkk);
          (have : kVal n (c002 2) = 2 := by simpa [c002] using hkk) ] <;> omega
      · rcases hB33_cards r h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> omega
      · have := (mem_filter.mp h).2; omega
      · have := (mem_filter.mp h).2; omega
    have hd3 : Disjoint (B6 ∪ B33 ∪ B3_0) B3_1 := by
      rw [disjoint_left]; intro r hr1 hr2
      have h2 := (mem_filter.mp hr2).2
      simp only [mem_union] at hr1
      rcases hr1 with ((h | h) | h)
      · simp only [B6, mem_insert, mem_singleton] at h
        have hkk := const_seq_kVal hn 2
        rcases h with rfl | rfl | rfl <;> [ (have : kVal n (c200 0) = 2 := by simpa [c200] using hkk);
          (have : kVal n (c020 1) = 2 := by simpa [c020] using hkk);
          (have : kVal n (c002 2) = 2 := by simpa [c002] using hkk) ] <;> omega
      · rcases hB33_cards r h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> omega
      · have := (mem_filter.mp h).2; omega
    have hd2 : Disjoint (B6 ∪ B33) B3_0 := by
      rw [disjoint_left]; intro r hr1 hr2
      have h2 := (mem_filter.mp hr2).2
      rw [mem_union] at hr1
      rcases hr1 with h | h
      · simp only [B6, mem_insert, mem_singleton] at h
        have hkk := const_seq_kVal hn 2
        rcases h with rfl | rfl | rfl <;> [ (have : kVal n (c200 0) = 2 := by simpa [c200] using hkk);
          (have : kVal n (c020 1) = 2 := by simpa [c020] using hkk);
          (have : kVal n (c002 2) = 2 := by simpa [c002] using hkk) ] <;> omega
      · rcases hB33_cards r h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> omega
    have hd1 : Disjoint B6 B33 := by
      rw [disjoint_left]; intro r hr1 hr2
      rcases hB33_cards r hr2 with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
        (simp only [B6, mem_insert, mem_singleton] at hr1;
         have hkk := const_seq_kVal hn 2;
         rcases hr1 with rfl | rfl | rfl <;>
         [ (have : kVal n (c200 0) = 2 := by simpa [c200] using hkk);
           (have : kVal n (c020 1) = 2 := by simpa [c020] using hkk);
           (have : kVal n (c002 2) = 2 := by simpa [c002] using hkk) ] <;> omega)
    rw [sum_union hd5, sum_union hd4, sum_union hd3, sum_union hd2, sum_union hd1]
  have hw6 : ∀ m : ℕ, 3 ≤ m →
      ∑ r ∈ B6, w m r = 6 ^ qCnt m 0 + 6 ^ qCnt m 1 + 6 ^ qCnt m 2 := by
    intro m _hm
    have hn01 : c200 ≠ c020 := by
      intro h; have := congrFun (congrFun h 0) ⟨0, by omega⟩; simp [c200, c020] at this
    have hn02 : c200 ≠ c002 := by
      intro h; have := congrFun (congrFun h 0) ⟨0, by omega⟩; simp [c200, c002] at this
    have hn12 : c020 ≠ c002 := by
      intro h; have := congrFun (congrFun h 1) ⟨0, by omega⟩; simp [c020, c002] at this
    dsimp [B6]
    rw [sum_insert (by simp [hn01, hn02]), sum_insert (by simp [hn12]), sum_singleton]
    have hc_fn : ∀ c : ℕ, c ≤ 2 → (GoodRowFin n (fun _ => c)).card =
        if c = 0 then 1 else if c = 1 then 3 else 6 := by
      intro c hc
      rw [card_goodRowFin hn (fun _ => hc) (by rw [const_seq_kVal hn c]; omega),
        const_seq_kVal hn c, Int.toNat_natCast, simplex_card_eq hc]
    have h1 := hc_fn 2 le_rfl
    have h0 := hc_fn 0 (by omega)
    dsimp [w, c200, c020, c002]
    rw [h1, h0]
    simp [add_assoc]
  have hw33 : ∀ m : ℕ, 3 ≤ m →
      ∑ r ∈ B33, w m r =
        3 ^ (qCnt m 0 + qCnt m 1) + 3 ^ (qCnt m 0 + qCnt m 2) + 3 ^ (qCnt m 1 + qCnt m 2) := by
    intro m _hm
    have hn01 : c110 ≠ c101 := by
      intro h; have := congrFun (congrFun h 1) ⟨0, by omega⟩; simp [c110, c101] at this
    have hn02 : c110 ≠ c011 := by
      intro h; have := congrFun (congrFun h 0) ⟨0, by omega⟩; simp [c110, c011] at this
    have hn12 : c101 ≠ c011 := by
      intro h; have := congrFun (congrFun h 0) ⟨0, by omega⟩; simp [c101, c011] at this
    dsimp [B33]
    rw [sum_insert (by simp [hn01, hn02]), sum_insert (by simp [hn12]), sum_singleton]
    have hc_fn : ∀ c : ℕ, c ≤ 2 → (GoodRowFin n (fun _ => c)).card =
        if c = 0 then 1 else if c = 1 then 3 else 6 := by
      intro c hc
      rw [card_goodRowFin hn (fun _ => hc) (by rw [const_seq_kVal hn c]; omega),
        const_seq_kVal hn c, Int.toNat_natCast, simplex_card_eq hc]
    have h1 := hc_fn 1 (by omega)
    have h0 := hc_fn 0 (by omega)
    dsimp [w, c110, c101, c011]
    rw [h1, h0]
    simp [pow_add]
    ring
  have hwB3 : ∀ (m : ℕ),
      (∑ r ∈ B3_0, w m r) + (∑ r ∈ B3_1, w m r) + (∑ r ∈ B3_2, w m r) =
        ((3 ^ qCnt n 0 - 3) + (3 ^ qCnt n 1 - 3) + (3 ^ qCnt n 2 - 3)) *
          (3 ^ qCnt m 0 + 3 ^ qCnt m 1 + 3 ^ qCnt m 2) := by
    intro m
    have hb0 : ∀ r ∈ B3_0, w m r = 3 ^ qCnt m 0 := by
      intro r hr
      have hf := mem_filter.mp hr
      have c0 := validTriple_card_eq hn hf.1 0
      have c1 := validTriple_card_eq hn hf.1 1
      have c2 := validTriple_card_eq hn hf.1 2
      simp only [hf.2.1, hf.2.2.1, hf.2.2.2, ↓reduceIte] at c0 c1 c2
      dsimp [w]; rw [c0, c1, c2]; simp
    have hb1 : ∀ r ∈ B3_1, w m r = 3 ^ qCnt m 1 := by
      intro r hr
      have hf := mem_filter.mp hr
      have c0 := validTriple_card_eq hn hf.1 0
      have c1 := validTriple_card_eq hn hf.1 1
      have c2 := validTriple_card_eq hn hf.1 2
      simp only [hf.2.1, hf.2.2.1, hf.2.2.2, ↓reduceIte] at c0 c1 c2
      dsimp [w]; rw [c0, c1, c2]; simp
    have hb2 : ∀ r ∈ B3_2, w m r = 3 ^ qCnt m 2 := by
      intro r hr
      have hf := mem_filter.mp hr
      have c0 := validTriple_card_eq hn hf.1 0
      have c1 := validTriple_card_eq hn hf.1 1
      have c2 := validTriple_card_eq hn hf.1 2
      simp only [hf.2.1, hf.2.2.1, hf.2.2.2, ↓reduceIte] at c0 c1 c2
      dsimp [w]; rw [c0, c1, c2]; simp
    rw [sum_congr rfl hb0, sum_congr rfl hb1, sum_congr rfl hb2,
      sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcard0 : B3_0.card = oneThreeCount n 0 := by
      dsimp [B3_0, oneThreeCount]
      congr 1; ext r; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun ⟨a, b, c⟩ => ⟨a, fun u hu => by fin_cases u <;> simp_all⟩,
         fun ⟨a, h⟩ => ⟨a, h 1 (by decide), h 2 (by decide)⟩⟩
    have hcard1 : B3_1.card = oneThreeCount n 1 := by
      dsimp [B3_1, oneThreeCount]
      congr 1; ext r; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun ⟨a, b, c⟩ => ⟨b, fun u hu => by fin_cases u <;> simp_all⟩,
         fun ⟨b, h⟩ => ⟨h 0 (by decide), b, h 2 (by decide)⟩⟩
    have hcard2 : B3_2.card = oneThreeCount n 2 := by
      dsimp [B3_2, oneThreeCount]
      congr 1; ext r; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun ⟨a, b, c⟩ => ⟨c, fun u hu => by fin_cases u <;> simp_all⟩,
         fun ⟨c, h⟩ => ⟨h 0 (by decide), h 1 (by decide), c⟩⟩
    rw [hcard0, hcard1, hcard2, (oneThreeCount_rot hn).1, (oneThreeCount_rot hn).2, oneThreeCount_zero hn]
    ring
  have hwB1 : ∀ m : ℕ, ∑ r ∈ B1, w m r = B1.card := by
    intro m
    have hb : ∀ r ∈ B1, w m r = 1 := by
      intro r hr
      have hf := mem_filter.mp hr
      have c0 := validTriple_card_eq hn hf.1 0
      have c1 := validTriple_card_eq hn hf.1 1
      have c2 := validTriple_card_eq hn hf.1 2
      simp only [hf.2.1, hf.2.2.1, hf.2.2.2, ↓reduceIte] at c0 c1 c2
      dsimp [w]; rw [c0, c1, c2]; simp
    rw [sum_congr rfl hb, sum_const, smul_eq_mul, mul_one]
  have hreassoc : ∀ a s0 s1 s2 b : ℕ, a + s0 + s1 + s2 + b = a + (s0 + s1 + s2) + b :=
    fun _ _ _ _ _ => by omega
  have hfn' := hfn
  rw [hsplit_sum n, hw6 n hn, hw33 n hn, hreassoc, hwB3 n, hwB1 n] at hfn'
  have hf3' := hf3
  rw [hsplit_sum 3, hw6 3 le_rfl, hw33 3 le_rfl, hreassoc, hwB3 3, hwB1 3, goodRect3_card hn] at hf3'
  have hq3 : qCnt 3 0 = 1 ∧ qCnt 3 1 = 1 ∧ qCnt 3 2 = 1 := by
    simpa using qCnt_three_mul 1
  rw [hq3.1, hq3.2.1, hq3.2.2] at hf3'
  have hq0_pos : 1 ≤ qCnt n 0 := Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
  have hq1_pos : 1 ≤ qCnt n 1 := Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
  have hq2_pos : 1 ≤ qCnt n 2 := Finset.card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
  have hge3_0 : 3 ≤ 3 ^ qCnt n 0 := Nat.le_self_pow (by omega) 3
  have hge3_1 : 3 ≤ 3 ^ qCnt n 1 := Nat.le_self_pow (by omega) 3
  have hge3_2 : 3 ≤ 3 ^ qCnt n 2 := Nat.le_self_pow (by omega) 3
  have hge6_0 : 2 * 3 ^ qCnt n 0 ≤ 6 ^ qCnt n 0 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have hge6_1 : 2 * 3 ^ qCnt n 1 ≤ 6 ^ qCnt n 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have hge6_2 : 2 * 3 ^ qCnt n 2 ≤ 6 ^ qCnt n 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have hge18 : 18 * (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ≤
      2 * (6 ^ qCnt n 0 + 6 ^ qCnt n 1 + 6 ^ qCnt n 2) +
      2 * (3 ^ (qCnt n 0 + qCnt n 1) + 3 ^ (qCnt n 0 + qCnt n 2) + 3 ^ (qCnt n 1 + qCnt n 2)) +
      (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ^ 2 := by
    rw [pow_add, pow_add, pow_add]
    nlinarith
  zify [hge3_0, hge3_1, hge3_2, hge18] at hfn' hf3' ⊢
  ring_nf at hfn' hf3' ⊢
  linarith

lemma a_formula {n : ℕ} (hn : 3 ≤ n) :
    3 * OMA.S_oeis_a145053.a n =
      (2 * ((6 : ℚ) ^ qCnt n 0 + 6 ^ qCnt n 1 + 6 ^ qCnt n 2) +
      2 * ((3 : ℚ) ^ (qCnt n 0 + qCnt n 1) + 3 ^ (qCnt n 0 + qCnt n 2) + 3 ^ (qCnt n 1 + qCnt n 2)) +
      ((3 : ℚ) ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ^ 2 -
      18 * ((3 : ℚ) ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) + 36) := by
  dsimp [OMA.S_oeis_a145053.a]
  rw [mul_div_cancel₀ _ (by norm_num), ncard_Good_eq hn, goodRect_diag_formula hn]
  have hge18 : 18 * (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ≤
      2 * (6 ^ qCnt n 0 + 6 ^ qCnt n 1 + 6 ^ qCnt n 2) +
      2 * (3 ^ (qCnt n 0 + qCnt n 1) + 3 ^ (qCnt n 0 + qCnt n 2) + 3 ^ (qCnt n 1 + qCnt n 2)) +
      (3 ^ qCnt n 0 + 3 ^ qCnt n 1 + 3 ^ qCnt n 2) ^ 2 := by
    have hq0_pos : 1 ≤ qCnt n 0 := Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
    have hq1_pos : 1 ≤ qCnt n 1 := Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
    have hq2_pos : 1 ≤ qCnt n 2 := Finset.card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
    have hp0 : 3 ≤ 3 ^ qCnt n 0 := Nat.le_self_pow (by omega) 3
    have hp1 : 3 ≤ 3 ^ qCnt n 1 := Nat.le_self_pow (by omega) 3
    have hp2 : 3 ≤ 3 ^ qCnt n 2 := Nat.le_self_pow (by omega) 3
    have hp60 : 2 * 3 ^ qCnt n 0 ≤ 6 ^ qCnt n 0 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
    have hp61 : 2 * 3 ^ qCnt n 1 ≤ 6 ^ qCnt n 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
    have hp62 : 2 * 3 ^ qCnt n 2 ≤ 6 ^ qCnt n 2 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
    rw [pow_add, pow_add, pow_add]
    nlinarith
  push_cast [hge18]
  ring

theorem main_proof : ∀ k : ℕ, 1 ≤ k →
    OMA.S_oeis_a145053.a (3 * k + 2) - 2 * OMA.S_oeis_a145053.a (3 * k + 1) + OMA.S_oeis_a145053.a (3 * k) =
      48 * 9 ^ (k - 1) ∧
    OMA.S_oeis_a145053.a (3 * k + 3) - 2 * OMA.S_oeis_a145053.a (3 * k + 2) + OMA.S_oeis_a145053.a (3 * k + 1) =
      48 * 9 ^ (k - 1) := by
  intro k hk
  have ha0 := a_formula (n := 3 * k) (by omega)
  have ha1 := a_formula (n := 3 * k + 1) (by omega)
  have ha2 := a_formula (n := 3 * k + 2) (by omega)
  have ha3 := a_formula (n := 3 * (k + 1)) (by omega)
  have hq0 := qCnt_three_mul k
  have hq1 := qCnt_three_mul_add_one k
  have hq2 := qCnt_three_mul_add_two k
  have hq3 := qCnt_three_mul (k + 1)
  rw [hq0.1, hq0.2.1, hq0.2.2] at ha0
  rw [hq1.1, hq1.2.1, hq1.2.2] at ha1
  rw [hq2.1, hq2.2.1, hq2.2.2] at ha2
  rw [hq3.1, hq3.2.1, hq3.2.2] at ha3
  rw [show 3 * (k + 1) = 3 * k + 3 by omega] at ha3
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hpow9 : (9 : ℚ) ^ k = 9 * 9 ^ (k - 1) := by conv_lhs => rw [hk_eq, pow_succ']
  have hpow3 : (3 : ℚ) ^ k * (3 : ℚ) ^ k = (9 : ℚ) ^ k := by
    rw [← mul_pow]; norm_num
  have h3succ : (3 : ℚ) ^ (k + 1) = 3 * (3 : ℚ) ^ k := pow_succ' 3 k
  have h6succ : (6 : ℚ) ^ (k + 1) = 6 * (6 : ℚ) ^ k := pow_succ' 6 k
  have h3add1 : (3 : ℚ) ^ (k + 1 + k) = 3 * ((3 : ℚ) ^ k * (3 : ℚ) ^ k) := by
    rw [show k + 1 + k = (k + k) + 1 by omega, pow_succ', pow_add]
  have h3add2 : (3 : ℚ) ^ (k + 1 + (k + 1)) = 9 * ((3 : ℚ) ^ k * (3 : ℚ) ^ k) := by
    rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add, pow_add]; ring
  have h3add0 : (3 : ℚ) ^ (k + k) = (3 : ℚ) ^ k * (3 : ℚ) ^ k := pow_add 3 k k
  simp only [h3succ, h6succ, h3add0, h3add1, h3add2, hpow3, hpow9] at ha0 ha1 ha2 ha3
  constructor <;> linarith

end OMA.OeisA145053

theorem OMA.solution : type_of% @OMA.S_oeis_a145053.main :=
  OMA.OeisA145053.main_proof
