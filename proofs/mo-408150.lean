import OMAStatements.S_mo_408150
import Mathlib

/-!
# mo-408150: every 3-graph on 7 vertices with 24 edges contains a tetrahedron (T(7,4,3) = 12)

Pass to the 11 missing triples: they must meet every 4-set. A depth-first search over such
coverings (branch on the first uncovered 4-set, exclude earlier branches, and prune when more than
4·budget 4-sets are uncovered, since a triple lies in four 4-sets) finds none. The search is
checked by the kernel in 13 independent subtrees; soundness is proved once for the search.
-/

namespace T743

open Finset

def Q : List (List Nat) := [[0,1,5,15], [0,2,6,16], [0,3,7,17], [0,4,8,18], [1,2,9,19], [1,3,10,20], [1,4,11,21], [2,3,12,22], [2,4,13,23], [3,4,14,24], [5,6,9,25], [5,7,10,26], [5,8,11,27], [6,7,12,28], [6,8,13,29], [7,8,14,30], [9,10,12,31], [9,11,13,32], [10,11,14,33], [12,13,14,34], [15,16,19,25], [15,17,20,26], [15,18,21,27], [16,17,22,28], [16,18,23,29], [17,18,24,30], [19,20,22,31], [19,21,23,32], [20,21,24,33], [22,23,24,34], [25,26,28,31], [25,27,29,32], [26,27,30,33], [28,29,30,34], [31,32,33,34]]
def tri : List (Finset (Fin 7)) := [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 1, 6}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 3, 4}, {0, 3, 5}, {0, 3, 6}, {0, 4, 5}, {0, 4, 6}, {0, 5, 6}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 4, 5}, {1, 4, 6}, {1, 5, 6}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6}, {2, 5, 6}, {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6}]
def four : List (Finset (Fin 7)) := [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 4, 5}, {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 5, 6}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]
def unc (G : Nat) : List (List Nat) := Q.filter (fun q => q.all (fun i => !G.testBit i))

def dead (E : Nat) (l : List (List Nat)) : Bool := l.any (fun q => q.all (fun i => E.testBit i))

def branch (f : Nat → Nat → Bool) (G : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | E, i :: is => if E.testBit i then branch f G E is
      else (f (G ||| 2 ^ i) E || branch f G (E ||| 2 ^ i) is)

def dfs : Nat → Nat → Nat → Bool
  | 0, G, _ => (unc G).isEmpty
  | k + 1, G, E => match unc G with
    | [] => true
    | q :: rest => if dead E (q :: rest) then false
        else if 4 * (k + 1) < rest.length + 1 then false
        else branch (dfs k) G E q

open Classical in
/-- The excess of a cover `s` over the current partial cover `G`. -/
noncomputable def X (s : Nat → Prop) (G : Nat) : Finset Nat :=
  (range 35).filter (fun i => s i ∧ G.testBit i = false)

/-- A cover of all 4-sets extending `G`, avoiding `E`, with at most `k` new triples. -/
def Cover (k G E : Nat) : Prop :=
  ∃ s : Nat → Prop, (∀ i, G.testBit i = true → s i) ∧ (∀ i, E.testBit i = true → ¬ s i) ∧
    (∀ q ∈ Q, ∃ i ∈ q, s i) ∧ (X s G).card ≤ k

theorem Q_lt : ∀ q ∈ Q, ∀ i ∈ q, i < 35 := by decide

theorem Q_fib : ∀ i, i < 35 → (Q.filter (fun q => decide (i ∈ q))).length ≤ 4 := by decide

lemma testBit_or_pow (G i j : Nat) : (G ||| 2 ^ i).testBit j = (G.testBit j || decide (i = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

lemma mem_unc {G : Nat} {q : List Nat} (h : q ∈ unc G) :
    q ∈ Q ∧ ∀ i ∈ q, G.testBit i = false := by
  unfold unc at h
  rw [List.mem_filter] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := List.all_eq_true.mp h.2 i hi
  simpa using this

lemma mem_X {s : Nat → Prop} {G i : Nat} (hs : s i) (hg : G.testBit i = false) (hi : i < 35) :
    i ∈ X s G := by
  classical
  unfold X; simp [hs, hg, hi]

lemma count_aux (s : Nat → Prop) (G : Nat) :
    ∀ L : List (List Nat), (∀ q ∈ L, ∃ i ∈ q, i ∈ X s G) →
      L.length ≤ ∑ i ∈ X s G, (L.filter (fun q => decide (i ∈ q))).length
  | [], _ => by simp
  | q :: L, h => by
    have ih := count_aux s G L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨i0, hi0q, hi0X⟩ := h q List.mem_cons_self
    have hsplit : ∀ i, ((q :: L).filter (fun q => decide (i ∈ q))).length =
        (if i ∈ q then 1 else 0) + (L.filter (fun q => decide (i ∈ q))).length := by
      intro i
      by_cases hiq : i ∈ q
      · simp [hiq]; omega
      · simp [hiq]
    simp only [hsplit, Finset.sum_add_distrib, List.length_cons]
    have h1 : 1 ≤ ∑ i ∈ X s G, (if i ∈ q then 1 else 0) := by
      have := Finset.single_le_sum (f := fun i => if i ∈ q then 1 else 0)
        (fun i _ => Nat.zero_le _) hi0X
      simpa [hi0q] using this
    omega

lemma count (s : Nat → Prop) (G : Nat) (hcov : ∀ q ∈ Q, ∃ i ∈ q, s i) :
    (unc G).length ≤ 4 * (X s G).card := by
  have hw : ∀ q ∈ unc G, ∃ i ∈ q, i ∈ X s G := by
    intro q hq
    obtain ⟨hqQ, hg⟩ := mem_unc hq
    obtain ⟨i, hiq, hsi⟩ := hcov q hqQ
    exact ⟨i, hiq, mem_X hsi (hg i hiq) (Q_lt q hqQ i hiq)⟩
  refine (count_aux s G (unc G) hw).trans ?_
  calc ∑ i ∈ X s G, ((unc G).filter (fun q => decide (i ∈ q))).length
      ≤ ∑ _i ∈ X s G, 4 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi35 : i < 35 := by
          classical
          unfold X at hi; exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        refine le_trans ?_ (Q_fib i hi35)
        unfold unc
        exact ((List.filter_sublist).filter _).length_le
    _ = 4 * (X s G).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma X_insert {s : Nat → Prop} {G i : Nat} (hs : s i) (hg : G.testBit i = false) (hi : i < 35) :
    (X s (G ||| 2 ^ i)).card + 1 = (X s G).card := by
  classical
  have hx : X s (G ||| 2 ^ i) = (X s G).erase i := by
    ext j
    unfold X
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, testBit_or_pow,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun e => h4 e.symm, h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h1, h2, h3, fun e => h0 e.symm⟩
  rw [hx, Finset.card_erase_add_one (mem_X hs hg hi)]

theorem branch_sound (f : Nat → Nat → Bool) (k G : Nat)
    (hf : ∀ G' E', f G' E' = false → ¬ Cover k G' E') (s : Nat → Prop)
    (hG : ∀ i, G.testBit i = true → s i) (hcov : ∀ q ∈ Q, ∃ i ∈ q, s i)
    (hX : (X s G).card ≤ k + 1) :
    ∀ (l : List Nat) (E : Nat), branch f G E l = false →
      (∀ i, E.testBit i = true → ¬ s i) →
      (∀ i ∈ l, s i → G.testBit i = false ∧ i < 35) → (∃ i ∈ l, s i) → False
  | [], _, _, _, _, ⟨_, hi, _⟩ => by simp at hi
  | i :: is, E, hb, hE, hl, ⟨j, hj, hsj⟩ => by
    unfold branch at hb
    by_cases hEi : E.testBit i = true
    · rw [if_pos hEi] at hb
      refine branch_sound f k G hf s hG hcov hX is E hb hE
        (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi')) ?_
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact absurd hsj (hE _ hEi)
      · exact ⟨j, hj', hsj⟩
    · rw [if_neg hEi, Bool.or_eq_false_iff] at hb
      by_cases hsi : s i
      · obtain ⟨hgi, hi35⟩ := hl i List.mem_cons_self hsi
        apply hf _ _ hb.1
        refine ⟨s, ?_, hE, hcov, ?_⟩
        · intro i' h'
          rw [testBit_or_pow, Bool.or_eq_true, decide_eq_true_eq] at h'
          rcases h' with h' | rfl
          · exact hG i' h'
          · exact hsi
        · have := X_insert hsi hgi hi35; omega
      · refine branch_sound f k G hf s hG hcov hX is (E ||| 2 ^ i) hb.2 ?_
          (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi')) ?_
        · intro i' h'
          rw [testBit_or_pow, Bool.or_eq_true, decide_eq_true_eq] at h'
          rcases h' with h' | rfl
          · exact hE i' h'
          · exact hsi
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact absurd hsj hsi
          · exact ⟨j, hj', hsj⟩

theorem nocover_of_branch {k : Nat} (f : Nat → Nat → Bool) (G E : Nat) (q : List Nat)
    (hq : q ∈ unc G) (hf : ∀ G' E', f G' E' = false → ¬ Cover k G' E')
    (hb : branch f G E q = false) : ¬ Cover (k + 1) G E := by
  rintro ⟨s, hG, hE, hcov, hX⟩
  obtain ⟨hqQ, hg⟩ := mem_unc hq
  obtain ⟨i, hiq, hsi⟩ := hcov q hqQ
  exact branch_sound f k G hf s hG hcov hX q E hb hE
    (fun i' hi' _ => ⟨hg i' hi', Q_lt q hqQ i' hi'⟩) ⟨i, hiq, hsi⟩

theorem sound : ∀ k G E, dfs k G E = false → ¬ Cover k G E
  | 0, G, E, h => by
    rintro ⟨s, _, _, hcov, hX⟩
    have hne : unc G ≠ [] := by
      intro he; simp [dfs, he] at h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
    have := count s G hcov
    have hl : 0 < (unc G).length := List.length_pos_of_mem hq
    omega
  | k + 1, G, E, h => by
    rintro ⟨s, hG, hE, hcov, hX⟩
    unfold dfs at h
    split at h
    · cases h
    · rename_i q rest heq
      have hq : q ∈ unc G := by rw [heq]; exact List.mem_cons_self
      by_cases hd : dead E (q :: rest) = true
      · obtain ⟨q', hq', hall⟩ := List.any_eq_true.mp hd
        rw [← heq] at hq'
        obtain ⟨hq'Q, _⟩ := mem_unc hq'
        obtain ⟨i, hiq, hsi⟩ := hcov q' hq'Q
        exact hE i (List.all_eq_true.mp hall i hiq) hsi
      · rw [if_neg hd] at h
        by_cases hc : 4 * (k + 1) < rest.length + 1
        · have := count s G hcov
          rw [heq, List.length_cons] at this
          omega
        · rw [if_neg hc] at h
          exact nocover_of_branch (dfs k) G E q hq (sound k) h ⟨s, hG, hE, hcov, hX⟩

set_option maxRecDepth 100000 in
def leaf0 : dfs 7 15 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf1 : dfs 7 23 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf2 : dfs 7 16391 24 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf3 : dfs 7 16777223 16408 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf4 : dfs 7 27 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf5 : dfs 7 8203 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf6 : dfs 7 8388619 8212 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf7 : dfs 7 4115 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf8 : dfs 7 12291 28 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf9 : dfs 7 8392707 8220 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf10 : dfs 7 4194323 4108 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf11 : dfs 7 4202499 4124 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf12 : dfs 7 12582915 12316 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf13 : dfs 7 29 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf14 : dfs 7 2061 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf15 : dfs 7 2097165 2066 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf16 : dfs 7 1045 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf17 : dfs 7 3077 26 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf18 : dfs 7 2098181 2074 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf19 : dfs 7 1048597 1034 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf20 : dfs 7 1050629 1050 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf21 : dfs 7 3145733 3098 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf22 : dfs 7 537 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf23 : dfs 7 2569 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf24 : dfs 7 2097673 2070 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf25 : dfs 7 1553 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf26 : dfs 7 3585 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf27 : dfs 7 2098689 2078 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf28 : dfs 7 1049105 1038 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf29 : dfs 7 1051137 1054 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf30 : dfs 7 3146241 3102 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf31 : dfs 7 524313 518 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf32 : dfs 7 526345 534 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf33 : dfs 7 2621449 2582 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf34 : dfs 7 525329 526 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf35 : dfs 7 527361 542 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf36 : dfs 7 2622465 2590 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf37 : dfs 7 1572881 1550 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf38 : dfs 7 1574913 1566 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf39 : dfs 7 3670017 3614 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf40 : dfs 7 30 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf41 : dfs 7 270 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf42 : dfs 7 262158 273 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf43 : dfs 7 150 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf44 : dfs 7 390 25 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf45 : dfs 7 262278 281 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf46 : dfs 7 131094 137 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf47 : dfs 7 131334 153 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf48 : dfs 7 393222 409 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf49 : dfs 7 90 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf50 : dfs 7 330 21 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf51 : dfs 7 262218 277 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf52 : dfs 7 210 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf53 : dfs 7 450 29 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf54 : dfs 7 262338 285 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf55 : dfs 7 131154 141 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf56 : dfs 7 131394 157 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf57 : dfs 7 393282 413 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf58 : dfs 7 65562 69 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf59 : dfs 7 65802 85 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf60 : dfs 7 327690 341 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf61 : dfs 7 65682 77 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf62 : dfs 7 65922 93 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf63 : dfs 7 327810 349 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf64 : dfs 7 196626 205 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf65 : dfs 7 196866 221 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf66 : dfs 7 458754 477 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf67 : dfs 7 60 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf68 : dfs 7 300 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf69 : dfs 7 262188 275 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf70 : dfs 7 180 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf71 : dfs 7 420 27 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf72 : dfs 7 262308 283 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf73 : dfs 7 131124 139 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf74 : dfs 7 131364 155 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf75 : dfs 7 393252 411 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf76 : dfs 7 120 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf77 : dfs 7 360 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf78 : dfs 7 262248 279 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf79 : dfs 7 240 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf80 : dfs 7 480 31 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf81 : dfs 7 262368 287 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf82 : dfs 7 131184 143 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf83 : dfs 7 131424 159 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf84 : dfs 7 393312 415 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf85 : dfs 7 65592 71 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf86 : dfs 7 65832 87 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf87 : dfs 7 327720 343 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf88 : dfs 7 65712 79 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf89 : dfs 7 65952 95 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf90 : dfs 7 327840 351 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf91 : dfs 7 196656 207 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf92 : dfs 7 196896 223 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf93 : dfs 7 458784 479 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf94 : dfs 7 32796 35 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf95 : dfs 7 33036 51 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf96 : dfs 7 294924 307 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf97 : dfs 7 32916 43 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf98 : dfs 7 33156 59 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf99 : dfs 7 295044 315 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf100 : dfs 7 163860 171 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf101 : dfs 7 164100 187 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf102 : dfs 7 425988 443 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf103 : dfs 7 32856 39 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf104 : dfs 7 33096 55 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf105 : dfs 7 294984 311 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf106 : dfs 7 32976 47 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf107 : dfs 7 33216 63 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf108 : dfs 7 295104 319 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf109 : dfs 7 163920 175 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf110 : dfs 7 164160 191 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf111 : dfs 7 426048 447 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf112 : dfs 7 98328 103 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf113 : dfs 7 98568 119 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf114 : dfs 7 360456 375 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf115 : dfs 7 98448 111 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf116 : dfs 7 98688 127 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf117 : dfs 7 360576 383 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf118 : dfs 7 229392 239 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf119 : dfs 7 229632 255 = false := by decide +kernel

set_option maxRecDepth 100000 in
def leaf120 : dfs 7 491520 511 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem node57 : ¬ Cover 8 229376 239 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(229392, 239), (229632, 255), (491520, 511)] : List (Nat × Nat))))) 229376 239 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(229392, 239), (229632, 255), (491520, 511)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 229392 239 leaf118)
    · exact (sound 7 229632 255 leaf119)
    · exact (sound 7 491520 511 leaf120)
  · decide

set_option maxRecDepth 100000 in
theorem node56 : ¬ Cover 8 98432 111 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(98448, 111), (98688, 127), (360576, 383)] : List (Nat × Nat))))) 98432 111 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(98448, 111), (98688, 127), (360576, 383)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 98448 111 leaf115)
    · exact (sound 7 98688 127 leaf116)
    · exact (sound 7 360576 383 leaf117)
  · decide

set_option maxRecDepth 100000 in
theorem node55 : ¬ Cover 8 98312 103 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(98328, 103), (98568, 119), (360456, 375)] : List (Nat × Nat))))) 98312 103 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(98328, 103), (98568, 119), (360456, 375)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 98328 103 leaf112)
    · exact (sound 7 98568 119 leaf113)
    · exact (sound 7 360456 375 leaf114)
  · decide

set_option maxRecDepth 100000 in
theorem node54 : ¬ Cover 8 163904 175 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(163920, 175), (164160, 191), (426048, 447)] : List (Nat × Nat))))) 163904 175 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(163920, 175), (164160, 191), (426048, 447)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 163920 175 leaf109)
    · exact (sound 7 164160 191 leaf110)
    · exact (sound 7 426048 447 leaf111)
  · decide

set_option maxRecDepth 100000 in
theorem node53 : ¬ Cover 8 32960 47 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(32976, 47), (33216, 63), (295104, 319)] : List (Nat × Nat))))) 32960 47 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32976, 47), (33216, 63), (295104, 319)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 32976 47 leaf106)
    · exact (sound 7 33216 63 leaf107)
    · exact (sound 7 295104 319 leaf108)
  · decide

set_option maxRecDepth 100000 in
theorem node52 : ¬ Cover 8 32840 39 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(32856, 39), (33096, 55), (294984, 311)] : List (Nat × Nat))))) 32840 39 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32856, 39), (33096, 55), (294984, 311)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 32856 39 leaf103)
    · exact (sound 7 33096 55 leaf104)
    · exact (sound 7 294984 311 leaf105)
  · decide

set_option maxRecDepth 100000 in
theorem node51 : ¬ Cover 8 163844 171 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(163860, 171), (164100, 187), (425988, 443)] : List (Nat × Nat))))) 163844 171 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(163860, 171), (164100, 187), (425988, 443)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 163860 171 leaf100)
    · exact (sound 7 164100 187 leaf101)
    · exact (sound 7 425988 443 leaf102)
  · decide

set_option maxRecDepth 100000 in
theorem node50 : ¬ Cover 8 32900 43 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(32916, 43), (33156, 59), (295044, 315)] : List (Nat × Nat))))) 32900 43 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32916, 43), (33156, 59), (295044, 315)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 32916 43 leaf97)
    · exact (sound 7 33156 59 leaf98)
    · exact (sound 7 295044 315 leaf99)
  · decide

set_option maxRecDepth 100000 in
theorem node49 : ¬ Cover 8 32780 35 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(32796, 35), (33036, 51), (294924, 307)] : List (Nat × Nat))))) 32780 35 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32796, 35), (33036, 51), (294924, 307)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 32796 35 leaf94)
    · exact (sound 7 33036 51 leaf95)
    · exact (sound 7 294924 307 leaf96)
  · decide

set_option maxRecDepth 100000 in
theorem node48 : ¬ Cover 8 196640 207 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(196656, 207), (196896, 223), (458784, 479)] : List (Nat × Nat))))) 196640 207 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(196656, 207), (196896, 223), (458784, 479)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 196656 207 leaf91)
    · exact (sound 7 196896 223 leaf92)
    · exact (sound 7 458784 479 leaf93)
  · decide

set_option maxRecDepth 100000 in
theorem node47 : ¬ Cover 8 65696 79 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(65712, 79), (65952, 95), (327840, 351)] : List (Nat × Nat))))) 65696 79 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65712, 79), (65952, 95), (327840, 351)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 65712 79 leaf88)
    · exact (sound 7 65952 95 leaf89)
    · exact (sound 7 327840 351 leaf90)
  · decide

set_option maxRecDepth 100000 in
theorem node46 : ¬ Cover 8 65576 71 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(65592, 71), (65832, 87), (327720, 343)] : List (Nat × Nat))))) 65576 71 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65592, 71), (65832, 87), (327720, 343)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 65592 71 leaf85)
    · exact (sound 7 65832 87 leaf86)
    · exact (sound 7 327720 343 leaf87)
  · decide

set_option maxRecDepth 100000 in
theorem node45 : ¬ Cover 8 131168 143 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(131184, 143), (131424, 159), (393312, 415)] : List (Nat × Nat))))) 131168 143 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(131184, 143), (131424, 159), (393312, 415)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 131184 143 leaf82)
    · exact (sound 7 131424 159 leaf83)
    · exact (sound 7 393312 415 leaf84)
  · decide

set_option maxRecDepth 100000 in
theorem node44 : ¬ Cover 8 224 15 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(240, 15), (480, 31), (262368, 287)] : List (Nat × Nat))))) 224 15 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(240, 15), (480, 31), (262368, 287)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 240 15 leaf79)
    · exact (sound 7 480 31 leaf80)
    · exact (sound 7 262368 287 leaf81)
  · decide

set_option maxRecDepth 100000 in
theorem node43 : ¬ Cover 8 104 7 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(120, 7), (360, 23), (262248, 279)] : List (Nat × Nat))))) 104 7 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(120, 7), (360, 23), (262248, 279)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 120 7 leaf76)
    · exact (sound 7 360 23 leaf77)
    · exact (sound 7 262248 279 leaf78)
  · decide

set_option maxRecDepth 100000 in
theorem node42 : ¬ Cover 8 131108 139 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(131124, 139), (131364, 155), (393252, 411)] : List (Nat × Nat))))) 131108 139 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(131124, 139), (131364, 155), (393252, 411)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 131124 139 leaf73)
    · exact (sound 7 131364 155 leaf74)
    · exact (sound 7 393252 411 leaf75)
  · decide

set_option maxRecDepth 100000 in
theorem node41 : ¬ Cover 8 164 11 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(180, 11), (420, 27), (262308, 283)] : List (Nat × Nat))))) 164 11 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(180, 11), (420, 27), (262308, 283)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 180 11 leaf70)
    · exact (sound 7 420 27 leaf71)
    · exact (sound 7 262308 283 leaf72)
  · decide

set_option maxRecDepth 100000 in
theorem node40 : ¬ Cover 8 44 3 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(60, 3), (300, 19), (262188, 275)] : List (Nat × Nat))))) 44 3 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(60, 3), (300, 19), (262188, 275)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 60 3 leaf67)
    · exact (sound 7 300 19 leaf68)
    · exact (sound 7 262188 275 leaf69)
  · decide

set_option maxRecDepth 100000 in
theorem node39 : ¬ Cover 8 196610 205 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(196626, 205), (196866, 221), (458754, 477)] : List (Nat × Nat))))) 196610 205 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(196626, 205), (196866, 221), (458754, 477)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 196626 205 leaf64)
    · exact (sound 7 196866 221 leaf65)
    · exact (sound 7 458754 477 leaf66)
  · decide

set_option maxRecDepth 100000 in
theorem node38 : ¬ Cover 8 65666 77 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(65682, 77), (65922, 93), (327810, 349)] : List (Nat × Nat))))) 65666 77 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65682, 77), (65922, 93), (327810, 349)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 65682 77 leaf61)
    · exact (sound 7 65922 93 leaf62)
    · exact (sound 7 327810 349 leaf63)
  · decide

set_option maxRecDepth 100000 in
theorem node37 : ¬ Cover 8 65546 69 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(65562, 69), (65802, 85), (327690, 341)] : List (Nat × Nat))))) 65546 69 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65562, 69), (65802, 85), (327690, 341)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 65562 69 leaf58)
    · exact (sound 7 65802 85 leaf59)
    · exact (sound 7 327690 341 leaf60)
  · decide

set_option maxRecDepth 100000 in
theorem node36 : ¬ Cover 8 131138 141 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(131154, 141), (131394, 157), (393282, 413)] : List (Nat × Nat))))) 131138 141 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(131154, 141), (131394, 157), (393282, 413)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 131154 141 leaf55)
    · exact (sound 7 131394 157 leaf56)
    · exact (sound 7 393282 413 leaf57)
  · decide

set_option maxRecDepth 100000 in
theorem node35 : ¬ Cover 8 194 13 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(210, 13), (450, 29), (262338, 285)] : List (Nat × Nat))))) 194 13 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(210, 13), (450, 29), (262338, 285)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 210 13 leaf52)
    · exact (sound 7 450 29 leaf53)
    · exact (sound 7 262338 285 leaf54)
  · decide

set_option maxRecDepth 100000 in
theorem node34 : ¬ Cover 8 74 5 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(90, 5), (330, 21), (262218, 277)] : List (Nat × Nat))))) 74 5 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(90, 5), (330, 21), (262218, 277)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 90 5 leaf49)
    · exact (sound 7 330 21 leaf50)
    · exact (sound 7 262218 277 leaf51)
  · decide

set_option maxRecDepth 100000 in
theorem node33 : ¬ Cover 8 131078 137 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(131094, 137), (131334, 153), (393222, 409)] : List (Nat × Nat))))) 131078 137 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(131094, 137), (131334, 153), (393222, 409)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 131094 137 leaf46)
    · exact (sound 7 131334 153 leaf47)
    · exact (sound 7 393222 409 leaf48)
  · decide

set_option maxRecDepth 100000 in
theorem node32 : ¬ Cover 8 134 9 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(150, 9), (390, 25), (262278, 281)] : List (Nat × Nat))))) 134 9 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(150, 9), (390, 25), (262278, 281)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 150 9 leaf43)
    · exact (sound 7 390 25 leaf44)
    · exact (sound 7 262278 281 leaf45)
  · decide

set_option maxRecDepth 100000 in
theorem node31 : ¬ Cover 8 14 1 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(30, 1), (270, 17), (262158, 273)] : List (Nat × Nat))))) 14 1 [0,4,8,18]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(30, 1), (270, 17), (262158, 273)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 30 1 leaf40)
    · exact (sound 7 270 17 leaf41)
    · exact (sound 7 262158 273 leaf42)
  · decide

set_option maxRecDepth 100000 in
theorem node30 : ¬ Cover 8 1572865 1550 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(1572881, 1550), (1574913, 1566), (3670017, 3614)] : List (Nat × Nat))))) 1572865 1550 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1572881, 1550), (1574913, 1566), (3670017, 3614)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 1572881 1550 leaf37)
    · exact (sound 7 1574913 1566 leaf38)
    · exact (sound 7 3670017 3614 leaf39)
  · decide

set_option maxRecDepth 100000 in
theorem node29 : ¬ Cover 8 525313 526 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(525329, 526), (527361, 542), (2622465, 2590)] : List (Nat × Nat))))) 525313 526 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(525329, 526), (527361, 542), (2622465, 2590)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 525329 526 leaf34)
    · exact (sound 7 527361 542 leaf35)
    · exact (sound 7 2622465 2590 leaf36)
  · decide

set_option maxRecDepth 100000 in
theorem node28 : ¬ Cover 8 524297 518 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(524313, 518), (526345, 534), (2621449, 2582)] : List (Nat × Nat))))) 524297 518 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(524313, 518), (526345, 534), (2621449, 2582)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 524313 518 leaf31)
    · exact (sound 7 526345 534 leaf32)
    · exact (sound 7 2621449 2582 leaf33)
  · decide

set_option maxRecDepth 100000 in
theorem node27 : ¬ Cover 8 1049089 1038 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(1049105, 1038), (1051137, 1054), (3146241, 3102)] : List (Nat × Nat))))) 1049089 1038 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1049105, 1038), (1051137, 1054), (3146241, 3102)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 1049105 1038 leaf28)
    · exact (sound 7 1051137 1054 leaf29)
    · exact (sound 7 3146241 3102 leaf30)
  · decide

set_option maxRecDepth 100000 in
theorem node26 : ¬ Cover 8 1537 14 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(1553, 14), (3585, 30), (2098689, 2078)] : List (Nat × Nat))))) 1537 14 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1553, 14), (3585, 30), (2098689, 2078)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 1553 14 leaf25)
    · exact (sound 7 3585 30 leaf26)
    · exact (sound 7 2098689 2078 leaf27)
  · decide

set_option maxRecDepth 100000 in
theorem node25 : ¬ Cover 8 521 6 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(537, 6), (2569, 22), (2097673, 2070)] : List (Nat × Nat))))) 521 6 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(537, 6), (2569, 22), (2097673, 2070)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 537 6 leaf22)
    · exact (sound 7 2569 22 leaf23)
    · exact (sound 7 2097673 2070 leaf24)
  · decide

set_option maxRecDepth 100000 in
theorem node24 : ¬ Cover 8 1048581 1034 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(1048597, 1034), (1050629, 1050), (3145733, 3098)] : List (Nat × Nat))))) 1048581 1034 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1048597, 1034), (1050629, 1050), (3145733, 3098)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 1048597 1034 leaf19)
    · exact (sound 7 1050629 1050 leaf20)
    · exact (sound 7 3145733 3098 leaf21)
  · decide

set_option maxRecDepth 100000 in
theorem node23 : ¬ Cover 8 1029 10 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(1045, 10), (3077, 26), (2098181, 2074)] : List (Nat × Nat))))) 1029 10 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1045, 10), (3077, 26), (2098181, 2074)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 1045 10 leaf16)
    · exact (sound 7 3077 26 leaf17)
    · exact (sound 7 2098181 2074 leaf18)
  · decide

set_option maxRecDepth 100000 in
theorem node22 : ¬ Cover 8 13 2 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(29, 2), (2061, 18), (2097165, 2066)] : List (Nat × Nat))))) 13 2 [1,4,11,21]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(29, 2), (2061, 18), (2097165, 2066)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 29 2 leaf13)
    · exact (sound 7 2061 18 leaf14)
    · exact (sound 7 2097165 2066 leaf15)
  · decide

set_option maxRecDepth 100000 in
theorem node21 : ¬ Cover 8 4194307 4108 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(4194323, 4108), (4202499, 4124), (12582915, 12316)] : List (Nat × Nat))))) 4194307 4108 [2,4,13,23]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(4194323, 4108), (4202499, 4124), (12582915, 12316)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 4194323 4108 leaf10)
    · exact (sound 7 4202499 4124 leaf11)
    · exact (sound 7 12582915 12316 leaf12)
  · decide

set_option maxRecDepth 100000 in
theorem node20 : ¬ Cover 8 4099 12 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(4115, 12), (12291, 28), (8392707, 8220)] : List (Nat × Nat))))) 4099 12 [2,4,13,23]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(4115, 12), (12291, 28), (8392707, 8220)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 4115 12 leaf7)
    · exact (sound 7 12291 28 leaf8)
    · exact (sound 7 8392707 8220 leaf9)
  · decide

set_option maxRecDepth 100000 in
theorem node19 : ¬ Cover 8 11 4 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(27, 4), (8203, 20), (8388619, 8212)] : List (Nat × Nat))))) 11 4 [2,4,13,23]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(27, 4), (8203, 20), (8388619, 8212)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 27 4 leaf4)
    · exact (sound 7 8203 20 leaf5)
    · exact (sound 7 8388619 8212 leaf6)
  · decide

set_option maxRecDepth 100000 in
theorem node18 : ¬ Cover 8 7 0 := by
  apply nocover_of_branch (k := 7) (fun G' E' => !(decide ((G', E') ∈ ([(15, 0), (23, 8), (16391, 24), (16777223, 16408)] : List (Nat × Nat))))) 7 0 [3,4,14,24]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(15, 0), (23, 8), (16391, 24), (16777223, 16408)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (sound 7 15 0 leaf0)
    · exact (sound 7 23 8 leaf1)
    · exact (sound 7 16391 24 leaf2)
    · exact (sound 7 16777223 16408 leaf3)
  · decide

set_option maxRecDepth 100000 in
theorem node17 : ¬ Cover 9 98304 103 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(98312, 103), (98432, 111), (229376, 239)] : List (Nat × Nat))))) 98304 103 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(98312, 103), (98432, 111), (229376, 239)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node55
    · exact node56
    · exact node57
  · decide

set_option maxRecDepth 100000 in
theorem node16 : ¬ Cover 9 32832 39 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(32840, 39), (32960, 47), (163904, 175)] : List (Nat × Nat))))) 32832 39 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32840, 39), (32960, 47), (163904, 175)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node52
    · exact node53
    · exact node54
  · decide

set_option maxRecDepth 100000 in
theorem node15 : ¬ Cover 9 32772 35 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(32780, 35), (32900, 43), (163844, 171)] : List (Nat × Nat))))) 32772 35 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32780, 35), (32900, 43), (163844, 171)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node49
    · exact node50
    · exact node51
  · decide

set_option maxRecDepth 100000 in
theorem node14 : ¬ Cover 9 65568 71 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(65576, 71), (65696, 79), (196640, 207)] : List (Nat × Nat))))) 65568 71 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65576, 71), (65696, 79), (196640, 207)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node46
    · exact node47
    · exact node48
  · decide

set_option maxRecDepth 100000 in
theorem node13 : ¬ Cover 9 96 7 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(104, 7), (224, 15), (131168, 143)] : List (Nat × Nat))))) 96 7 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(104, 7), (224, 15), (131168, 143)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node43
    · exact node44
    · exact node45
  · decide

set_option maxRecDepth 100000 in
theorem node12 : ¬ Cover 9 36 3 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(44, 3), (164, 11), (131108, 139)] : List (Nat × Nat))))) 36 3 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(44, 3), (164, 11), (131108, 139)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node40
    · exact node41
    · exact node42
  · decide

set_option maxRecDepth 100000 in
theorem node11 : ¬ Cover 9 65538 69 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(65546, 69), (65666, 77), (196610, 205)] : List (Nat × Nat))))) 65538 69 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(65546, 69), (65666, 77), (196610, 205)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node37
    · exact node38
    · exact node39
  · decide

set_option maxRecDepth 100000 in
theorem node10 : ¬ Cover 9 66 5 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(74, 5), (194, 13), (131138, 141)] : List (Nat × Nat))))) 66 5 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(74, 5), (194, 13), (131138, 141)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node34
    · exact node35
    · exact node36
  · decide

set_option maxRecDepth 100000 in
theorem node9 : ¬ Cover 9 6 1 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(14, 1), (134, 9), (131078, 137)] : List (Nat × Nat))))) 6 1 [0,3,7,17]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(14, 1), (134, 9), (131078, 137)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node31
    · exact node32
    · exact node33
  · decide

set_option maxRecDepth 100000 in
theorem node8 : ¬ Cover 9 524289 518 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(524297, 518), (525313, 526), (1572865, 1550)] : List (Nat × Nat))))) 524289 518 [1,3,10,20]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(524297, 518), (525313, 526), (1572865, 1550)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node28
    · exact node29
    · exact node30
  · decide

set_option maxRecDepth 100000 in
theorem node7 : ¬ Cover 9 513 6 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(521, 6), (1537, 14), (1049089, 1038)] : List (Nat × Nat))))) 513 6 [1,3,10,20]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(521, 6), (1537, 14), (1049089, 1038)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node25
    · exact node26
    · exact node27
  · decide

set_option maxRecDepth 100000 in
theorem node6 : ¬ Cover 9 5 2 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(13, 2), (1029, 10), (1048581, 1034)] : List (Nat × Nat))))) 5 2 [1,3,10,20]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(13, 2), (1029, 10), (1048581, 1034)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node22
    · exact node23
    · exact node24
  · decide

set_option maxRecDepth 100000 in
theorem node5 : ¬ Cover 9 3 0 := by
  apply nocover_of_branch (k := 8) (fun G' E' => !(decide ((G', E') ∈ ([(7, 0), (11, 4), (4099, 12), (4194307, 4108)] : List (Nat × Nat))))) 3 0 [2,3,12,22]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(7, 0), (11, 4), (4099, 12), (4194307, 4108)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node18
    · exact node19
    · exact node20
    · exact node21
  · decide

set_option maxRecDepth 100000 in
theorem node4 : ¬ Cover 10 32768 35 := by
  apply nocover_of_branch (k := 9) (fun G' E' => !(decide ((G', E') ∈ ([(32772, 35), (32832, 39), (98304, 103)] : List (Nat × Nat))))) 32768 35 [0,2,6,16]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(32772, 35), (32832, 39), (98304, 103)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node15
    · exact node16
    · exact node17
  · decide

set_option maxRecDepth 100000 in
theorem node3 : ¬ Cover 10 32 3 := by
  apply nocover_of_branch (k := 9) (fun G' E' => !(decide ((G', E') ∈ ([(36, 3), (96, 7), (65568, 71)] : List (Nat × Nat))))) 32 3 [0,2,6,16]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(36, 3), (96, 7), (65568, 71)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node12
    · exact node13
    · exact node14
  · decide

set_option maxRecDepth 100000 in
theorem node2 : ¬ Cover 10 2 1 := by
  apply nocover_of_branch (k := 9) (fun G' E' => !(decide ((G', E') ∈ ([(6, 1), (66, 5), (65538, 69)] : List (Nat × Nat))))) 2 1 [0,2,6,16]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(6, 1), (66, 5), (65538, 69)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node9
    · exact node10
    · exact node11
  · decide

set_option maxRecDepth 100000 in
theorem node1 : ¬ Cover 10 1 0 := by
  apply nocover_of_branch (k := 9) (fun G' E' => !(decide ((G', E') ∈ ([(3, 0), (5, 2), (513, 6), (524289, 518)] : List (Nat × Nat))))) 1 0 [1,2,9,19]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(3, 0), (5, 2), (513, 6), (524289, 518)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node5
    · exact node6
    · exact node7
    · exact node8
  · decide

set_option maxRecDepth 100000 in
theorem node0 : ¬ Cover 11 0 0 := by
  apply nocover_of_branch (k := 10) (fun G' E' => !(decide ((G', E') ∈ ([(1, 0), (2, 1), (32, 3), (32768, 35)] : List (Nat × Nat))))) 0 0 [0,1,5,15]
  · decide
  · intro G' E' h
    have hm : (G', E') ∈ ([(1, 0), (2, 1), (32, 3), (32768, 35)] : List (Nat × Nat)) := by
      by_contra hc; simp [hc] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact node1
    · exact node2
    · exact node3
    · exact node4
  · decide

def triF (i : Nat) : Finset (Fin 7) := tri.getD i ∅
def fourF (j : Nat) : Finset (Fin 7) := four.getD j ∅

theorem Q_get : ∀ q ∈ Q, ∃ j, j < 35 ∧ Q.getD j [] = q := by decide +kernel
theorem Q_sub : ∀ j, j < 35 → ∀ i, i < 35 → (i ∈ Q.getD j [] ↔ triF i ⊆ fourF j) := by decide +kernel
theorem tri_all : ∀ t : Finset (Fin 7), t.card = 3 → ∃ i, i < 35 ∧ triF i = t := by decide +kernel
theorem tri_inj : ∀ i, i < 35 → ∀ i', i' < 35 → triF i = triF i' → i = i' := by decide +kernel
theorem four_card : ∀ j, j < 35 → (fourF j).card = 4 := by decide +kernel

lemma set_triple {e : Set (Fin 7)} (he : e.encard = 3) : ∃ i, i < 35 ∧ (triF i : Set (Fin 7)) = e := by
  have hfin : e.Finite := Set.toFinite e
  have hc : hfin.toFinset.card = 3 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [he] at this
    exact_mod_cast this.symm
  obtain ⟨i, hi, ht⟩ := tri_all _ hc
  exact ⟨i, hi, by rw [ht, Set.Finite.coe_toFinset]⟩

theorem nocover : ¬ Cover 11 0 0 := by
  exact node0

end T743

open T743 in
theorem OMA.solution : type_of% @OMA.S_mo_408150.main := by
  classical
  intro H hV hE h3
  by_contra hno
  push Not at hno
  let s : Nat → Prop := fun i => (triF i : Set (Fin 7)) ∉ H.edgeSet
  apply nocover
  refine ⟨s, by simp, by simp, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Q_get q hq
    have h4 : ((fourF j : Set (Fin 7))).encard = 4 := by
      rw [Set.encard_coe_eq_coe_finsetCard, four_card j hj]; rfl
    obtain ⟨e, hsub, he3, hnot⟩ := hno _ h4 (by rw [hV]; exact Set.subset_univ _)
    obtain ⟨i, hi, hte⟩ := set_triple he3
    refine ⟨i, (Q_sub j hj i hi).mpr ?_, ?_⟩
    · rw [← Finset.coe_subset, hte]; exact hsub
    · show (triF i : Set (Fin 7)) ∉ H.edgeSet
      rw [hte]; exact hnot
  · -- the 24 edges are 24 of the 35 triples, so 11 triples are missing
    let A := (Finset.range 35).filter (fun i => (triF i : Set (Fin 7)) ∈ H.edgeSet)
    have hEA : H.edgeSet = ↑(A.image (fun i => (triF i : Set (Fin 7)))) := by
      ext e
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, A, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro he
        obtain ⟨i, hi, hte⟩ := set_triple (h3 e he)
        exact ⟨i, ⟨hi, hte ▸ he⟩, hte⟩
      · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
    have hAcard : A.card = 24 := by
      have hinj : Set.InjOn (fun i => (triF i : Set (Fin 7))) A := by
        intro i hi i' hi' h
        simp only [A, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hi'
        exact tri_inj i hi.1 i' hi'.1 (Finset.coe_injective h)
      have := hE
      rw [hEA, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at this
      exact_mod_cast this
    have hX : X s 0 = (Finset.range 35).filter (fun i => ¬ (triF i : Set (Fin 7)) ∈ H.edgeSet) := by
      unfold X; ext i; simp [s]
    rw [hX]
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.range 35) (p := fun i => (triF i : Set (Fin 7)) ∈ H.edgeSet)
    simp only [Finset.card_range] at this
    change A.card + _ = 35 at this
    omega
