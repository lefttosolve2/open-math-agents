import OMAStatements.S_oeis_a237590
import Mathlib

namespace A237590Proof

private def countCuts {α : Type*} (R : α → α → Bool) : α → List α → ℕ
  | _, [] => 0
  | b, a :: as => (if R b a then 0 else 1) + countCuts R a as

private lemma splitBy_loop_length {α : Type*} (R : α → α → Bool) :
    ∀ (l : List α) (b : α) (g : List α) (gs : List (List α)),
      (List.splitBy.loop R l b g gs).length = gs.length + 1 + countCuts R b l
  | [], b, g, gs => by simp [List.splitBy.loop, countCuts]
  | a :: as, b, g, gs => by
    simp only [List.splitBy.loop, countCuts]
    cases h : R b a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [splitBy_loop_length R as a [] ((b :: g).reverse :: gs)]
      simp; omega
    · simp only [↓reduceIte]
      rw [splitBy_loop_length R as a (b :: g) gs]
      omega

private lemma splitBy_cons_length {α : Type*} (R : α → α → Bool) (b : α) (as : List α) :
    ((b :: as).splitBy R).length = 1 + countCuts R b as := by
  simpa [List.splitBy] using splitBy_loop_length R as b [] []

private abbrev headPred (k d : ℕ) : Prop :=
  Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d

private lemma headPred_iff_cut {k b a : ℕ} (hk : 1 ≤ k)
    (hb : b ∈ k.divisors) (ha : a ∈ k.divisors) (hba : b < a)
    (hmax : ∀ j ∈ k.divisors, j < a → j ≤ b) :
    headPred k a ↔ ¬ (a ≤ 2 * b) := by
  constructor
  · rintro ⟨hodd, hle⟩ h2
    have hle' : 2 * b ≤ a := hle b hb hba
    have heq : a = 2 * b := by omega
    rw [heq] at hodd
    rcases hodd with ⟨m, hm⟩
    omega
  · intro hnot
    have hlt : 2 * b < a := by omega
    refine ⟨?_, fun j hj hja => ?_⟩
    · by_contra hno
      rw [Nat.not_odd_iff_even] at hno
      rcases hno with ⟨m, hm⟩
      have ha_dvd : a ∣ k := (Nat.mem_divisors.mp ha).1
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
      have hm_dvd : m ∣ k := dvd_trans ⟨2, by omega⟩ ha_dvd
      have hm_mem : m ∈ k.divisors := Nat.mem_divisors.mpr ⟨hm_dvd, by omega⟩
      have hma : m < a := by omega
      have hmb : m ≤ b := hmax m hm_mem hma
      omega
    · have hjb : j ≤ b := hmax j hj hja
      omega

private lemma countCuts_eq_countP_aux (k : ℕ) (hk : 1 ≤ k) :
    ∀ (as : List ℕ) (b : ℕ),
      b ∈ k.divisors →
      as.Pairwise (· < ·) →
      (∀ x, x ∈ as ↔ x ∈ k.divisors ∧ b < x) →
      countCuts (fun d e => decide (e ≤ 2 * d)) b as =
        as.countP (fun d => decide (headPred k d))
  | [], _, _, _, _ => rfl
  | a :: t, b, hb, hpw, hmem => by
    have ha_mem : a ∈ k.divisors ∧ b < a := (hmem a).mp (List.mem_cons_self ..)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hmax : ∀ j ∈ k.divisors, j < a → j ≤ b := by
      intro j hj hja
      by_contra hnot
      have hbj : b < j := by omega
      have hj_in : j ∈ a :: t := (hmem j).mpr ⟨hj, hbj⟩
      rcases List.mem_cons.mp hj_in with rfl | hjt
      · exact lt_irrefl _ hja
      · exact absurd (hpw_cons.1 j hjt) (by omega)
    have hiff := headPred_iff_cut hk hb ha_mem.1 ha_mem.2 hmax
    have hmem_t : ∀ x, x ∈ t ↔ x ∈ k.divisors ∧ a < x := by
      intro x
      constructor
      · intro hxt
        exact ⟨((hmem x).mp (List.mem_cons_of_mem a hxt)).1, hpw_cons.1 x hxt⟩
      · rintro ⟨hxk, hax⟩
        have hx_in : x ∈ a :: t := (hmem x).mpr ⟨hxk, lt_trans ha_mem.2 hax⟩
        rcases List.mem_cons.mp hx_in with rfl | hxt
        · exact (lt_irrefl _ hax).elim
        · exact hxt
    have hih := countCuts_eq_countP_aux k hk t a ha_mem.1 hpw_cons.2 hmem_t
    simp only [countCuts, List.countP_cons, hih]
    by_cases hcut : a ≤ 2 * b
    · have hnp : ¬ headPred k a := fun hp => hiff.mp hp hcut
      rw [if_pos (decide_eq_true hcut), if_neg (by simpa using hnp)]
      omega
    · have hp : headPred k a := hiff.mpr hcut
      rw [if_neg (by simpa using hcut), if_pos (decide_eq_true hp)]
      omega

private lemma pairwise_lt_of_pairwise_le_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: t, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun x hx => ?_, pairwise_lt_of_pairwise_le_nodup hle.2 hnd.2⟩
    have hax : a ≤ x := hle.1 x hx
    have hne : a ≠ x := fun h => hnd.1 (h ▸ hx)
    omega

private lemma sigmaParts_eq_blockCount (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_oeis_a237590.sigmaParts k = OMA.S_oeis_a237590.blockCount k := by
  simp only [OMA.S_oeis_a237590.sigmaParts, OMA.S_oeis_a237590.blockCount]
  have hmem : ∀ x, x ∈ k.divisors.sort (· ≤ ·) ↔ x ∈ k.divisors := fun x =>
    Finset.mem_sort (· ≤ ·)
  have hpw : (k.divisors.sort (· ≤ ·)).Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_nodup (Finset.pairwise_sort k.divisors (· ≤ ·))
      (Finset.sort_nodup k.divisors (· ≤ ·))
  have h1mem : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
  cases hL : k.divisors.sort (· ≤ ·) with
  | nil =>
    have := (hmem 1).mpr h1mem
    rw [hL] at this
    exact (List.not_mem_nil this).elim
  | cons b as =>
    rw [hL] at hpw
    have hpw_cons := List.pairwise_cons.mp hpw
    have hb_mem : b ∈ k.divisors := (hmem b).mp (by rw [hL]; exact List.mem_cons_self ..)
    have hb1 : b = 1 := by
      have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb_mem).1 (by omega)
      have h1in : 1 ∈ b :: as := by rw [← hL]; exact (hmem 1).mpr h1mem
      rcases List.mem_cons.mp h1in with h | h
      · exact h.symm
      · have := hpw_cons.1 1 h; omega
    subst hb1
    have hmem_as : ∀ x, x ∈ as ↔ x ∈ k.divisors ∧ 1 < x := by
      intro x
      constructor
      · intro hx
        exact ⟨(hmem x).mp (by rw [hL]; exact List.mem_cons_of_mem 1 hx), hpw_cons.1 x hx⟩
      · rintro ⟨hxk, h1x⟩
        have hxin : x ∈ (1 : ℕ) :: as := by rw [← hL]; exact (hmem x).mpr hxk
        rcases List.mem_cons.mp hxin with rfl | hx
        · omega
        · exact hx
    have hp1 : headPred k 1 := by
      refine ⟨odd_one, fun j hj hlt => ?_⟩
      have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj).1 (by omega)
      omega
    have hcount := countCuts_eq_countP_aux k hk as 1 h1mem hpw_cons.2 hmem_as
    rw [splitBy_cons_length]
    change ((1 : ℕ) :: as).countP (fun d => decide (headPred k d)) = _
    rw [List.countP_cons, if_pos (decide_eq_true hp1), hcount]
    omega

private lemma main_proof (n : ℕ) (_hn : 1 ≤ n) :
    OMA.S_oeis_a237590.a n = ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a237590.blockCount k := by
  rw [OMA.S_oeis_a237590.a]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact sigmaParts_eq_blockCount k (Finset.mem_Icc.mp hk).1

end A237590Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a237590.main :=
  fun n hn => A237590Proof.main_proof n hn
