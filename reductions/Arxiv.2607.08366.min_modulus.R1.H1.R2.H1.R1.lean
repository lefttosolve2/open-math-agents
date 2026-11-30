import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

-- Reduction Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R1 of step Arxiv.2607.08366.min_modulus.R1.H1.R2.H1
-- Credit: @ahengyuc
--
-- Idea: telescoping. For a valid `n`-set `A` modulo an odd `N`, write `hA` for the `h`-fold sumset.
-- The step asks for `#(5A) ≥ C(n,1) + ... + C(n,5)`. It follows from the incremental bounds
--   `#((h-1)A) + C(n,h) ≤ #(hA)`   for `h = 2, 3, 4, 5`,
-- starting from `#A = n`. The case `h = 2` is proved here: all sums of 2-multisets of a valid set
-- are distinct (Sidon property, and `2a = b + c` forces `a = b = c` since `N` is odd), so
-- `#(A + A) = C(n + 1, 2) = n + C(n, 2)`. The cases `h = 3, 4, 5` are the hypotheses.
-- Evidence: a brute-force search (n ≤ 6 over all odd N up to 2^n + 40, about 12,500 valid sets;
-- plus random valid sets: 104 with n = 7, 78 with n = 8, 1 with n = 9) found no violation of the
-- incremental bound for any 2 ≤ h < min(n, 6). At h = n it can fail only because
-- `(n-1)A` is already all of `ZMod N`. The bound is tight at A = {2^k - 1} modulo 2^n - 1.

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma mul_two_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : 2 * x = 2 * y) : x = y :=
  mul_two_inj hodd h

private lemma add_self_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : x + x = y + y) : x = y :=
  mul_two_cancel hodd (by linear_combination h)

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Sidon + No-3-AP combined: if `a + b = c + d` in `A` with `c ≠ d`, then `{a, b} = {c, d}`. -/
private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

/-- No 3-AP: `a + b = 2 * c` with `a, b, c ∈ A` forces `a = c ∧ b = c`. -/
private lemma no_3ap_of_valid_odd {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := mul_two_cancel hodd (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])

/-- Distinctness of pair differences in a valid odd set. -/
private lemma diff_inj_of_valid {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := no_3ap_of_valid_odd hodd hv ha hd hc (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

/-- No `2 * x + y = u + v + w` when `u, v, w` are distinct elements of `A`. -/
private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x y u v w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 2 * x + y = u + v + w) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, y}
  let Q : Finset (ZMod N) := {u, v, w}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 3 := by
    simp [Q, Finset.card_insert_of_notMem, huv, huw, hvw]
  have hQsum : ∑ z ∈ Q, z = u + v + w := by
    simp [Q, Finset.sum_insert, huv, huw, hvw]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 2 ≤ P.count x := by
    simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- No `4 * x = a + b + c + d` when `a, b, c, d` are 4 distinct elements of `A`. -/
private lemma no_four_eq_four_distinct {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x a b c d : ZMod N} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : 4 * x = a + b + c + d) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, x, x}
  let Q : Finset (ZMod N) := {a, b, c, d}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl; exact hx
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hQsum : ∑ z ∈ Q, z = a + b + c + d := by
    simp [Q, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 4 ≤ P.count x := by simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- Distinct `k`-subset sums of a valid set `A`: `#((A.powersetCard k).image sum) = (#A).choose k`. -/
private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]


private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

/-- Double-counting first moment: `∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, deg(g)`. -/
private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Double-counting second moment over `A.offDiag`. -/
private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (Finset.mem_offDiag.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have hcard : #(B.offDiag) = #B * (#B - 1) := by
    have := Finset.offDiag_card (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, B]
  tauto

private lemma bonferroni_k3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

private lemma bonferroni_k4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h6U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith

private lemma card_sum3_bound {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : ZMod N → Finset (ZMod N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have hTcard : ∀ z ∈ A, #(T z) = #A := fun z _ => by
    apply Finset.card_image_of_injective
    intro a b hab; linear_combination hab
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  let L_ord := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #L_ord + #U_ord = #A.offDiag at h1
    have h2 := Finset.offDiag_card (s := A)
    have h3 : #A * #A - #A = #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hinter_le : ∀ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤
      if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then 1 else 0 := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
    split_ifs with hL
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases Finset.mem_inter.1 hg1 with ⟨h11, h12⟩
      rcases Finset.mem_inter.1 hg2 with ⟨h21, h22⟩
      rcases Finset.mem_image.1 h11 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.1 h12 with ⟨b1, hb1, heq1⟩
      rcases Finset.mem_image.1 h21 with ⟨a2, ha2, rfl⟩
      rcases Finset.mem_image.1 h22 with ⟨b2, hb2, heq2⟩
      have hba1 : b1 - a1 = 2 * (p.1 - p.2) := by linear_combination heq1
      have hba2 : b2 - a2 = 2 * (p.1 - p.2) := by linear_combination heq2
      have hne_b1a1 : b1 ≠ a1 := by
        intro h; subst h
        have : 2 * p.1 = 2 * p.2 := by linear_combination -hba1
        exact hne (mul_two_cancel hodd this)
      have hdi := diff_inj_of_valid hodd hv hb1 ha1 hb2 ha2 hne_b1a1 (by rw [hba1, hba2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
      rcases Finset.mem_image.1 hg1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨b, hb, heq⟩
      exact hL ⟨b, hb, a, ha, by linear_combination -heq⟩
  have hS2_le : ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤ #L_ord := by
    calc ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2)
        ≤ ∑ p ∈ A.offDiag, (if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then (1 : ℕ) else 0) :=
          Finset.sum_le_sum hinter_le
      _ = #L_ord := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hbon := bonferroni_k3 A T
  rw [hS1] at hbon
  have hR3_2 : 2 * (#A + (#A).choose 2) + #U_ord ≤ 2 * #R3 := by
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    have hsq : #A * #A = #A + #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]; ring
    change 2 * (#A * #A) ≤ 2 * #R3 + _ at hbon
    omega
  have hdj : Disjoint R3 S3 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgT⟩
    rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨P, hP, hPsum⟩
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
    have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
    obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
    obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
    have hvu : v ≠ u := (Finset.mem_erase.1 hvPe).1
    have hwu : w ≠ u := (Finset.mem_erase.1 (by rw [hPeeq]; simp)).1
    have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
    have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by simp [hvu.symm, hwu.symm]
    rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm] at hPsum
    exact no_two_plus_one_eq_three hv hz hy (hP.1 huP)
      (hP.1 (Finset.mem_erase.1 hvPe).2) (hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2)
      hvu.symm hwu.symm hwv.symm (by linear_combination -hPsum)
  have hsub : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgT⟩
      rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
      have hzz : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      exact Finset.mem_add.2 ⟨z + z, hzz, y, hy, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
      obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
      have hvu : v ≠ u := (Finset.mem_erase.1 hvPe).1
      have hwu : w ≠ u := (Finset.mem_erase.1 (by rw [hPeeq]; simp)).1
      have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
      have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by simp [hvu.symm, hwu.symm]
      rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm]
      have huv : u + v ∈ A + A :=
        Finset.mem_add.2 ⟨u, hP.1 huP, v, hP.1 (Finset.mem_erase.1 hvPe).2, rfl⟩
      exact Finset.mem_add.2 ⟨u + v, huv, w, hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2,
        by ring⟩
  have hS3card : #S3 = (#A).choose 3 := card_powersetCard_sum hv 3
  have hcard_le : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #U_ord ≤ 2 * #(A + A + A)
  omega

/-- Sums of 2-multisets of a valid set modulo an odd `N` are pairwise distinct. -/
private lemma pair_sum_eq {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (heq : a + b = c + d) : s(a, b) = s(c, d) := by
  by_cases hcd : c = d
  · subst hcd
    by_cases hab : a = b
    · subst hab
      have : a = c := mul_two_cancel hodd (by linear_combination heq)
      rw [this]
    · rcases sidon_of_valid hv hc hc ha hb hab heq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1.symm.trans h2) hab
      · exact absurd (h2.symm.trans h1) hab
  · rcases sidon_of_valid hv ha hb hc hd hcd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- The case `h = 2` of the incremental bound. -/
private lemma two_step {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A + (#A).choose 2 ≤ #(A + A) := by
  classical
  let f : Sym2 (ZMod N) → ZMod N := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩
  have hmaps : ∀ z ∈ A.sym2, f z ∈ A + A := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      rw [Finset.mk_mem_sym2_iff] at hz
      exact Finset.add_mem_add hz.1 hz.2
  have hinj : Set.InjOn f (A.sym2 : Set (Sym2 (ZMod N))) := by
    intro z hz w hw hzw
    induction z using Sym2.ind with
    | h a b =>
      induction w using Sym2.ind with
      | h c d =>
        rw [Finset.mem_coe, Finset.mk_mem_sym2_iff] at hz hw
        exact pair_sum_eq hodd hv hz.1 hz.2 hw.1 hw.2 hzw
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_sym2] at hcard
  have : (#A + 1).choose 2 = #A + (#A).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

/-- `A + A` is the image of the 2-multisets of `A`. -/
private lemma two_upper {N : ℕ} {A : Finset (ZMod N)} :
    #(A + A) ≤ #A + (#A).choose 2 := by
  classical
  let f : Sym2 (ZMod N) → ZMod N := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩
  have hsub : A + A ⊆ A.sym2.image f := by
    intro x hx
    rcases Finset.mem_add.1 hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.2 ⟨s(a, b), Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sym2] at h1
  have : (#A + 1).choose 2 = #A + (#A).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

/-- The case `h = 3` of the incremental bound. -/
private lemma three_step {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #(A + A) + (#A).choose 3 ≤ #(A + A + A) := by
  have h3 := card_sum3_bound hodd hv
  have h2 := two_upper (A := A)
  omega

/-- Incremental bound at `h = 4`. -/
def H1 : Prop := ∀ (N : ℕ), N % 2 = 1 → ∀ A : Finset (ZMod N), IsValidMod A → 4 < #A →
  #(A + A + A) + (#A).choose 4 ≤ #(A + A + A + A)

/-- Incremental bound at `h = 5`. -/
def H2 : Prop := ∀ (N : ℕ), N % 2 = 1 → ∀ A : Finset (ZMod N), IsValidMod A → 5 < #A →
  #(A + A + A + A) + (#A).choose 5 ≤ #(A + A + A + A + A)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.H1 := by
  intro h4 h5 n N hn hodd A hA hv
  have e2 := two_step hodd hv
  have e3 := three_step hodd hv
  have e4 := h4 N hodd A hv (by omega)
  have e5 := h5 N hodd A hv (by omega)
  rw [hA] at e2 e3 e4 e5
  have hsum : ∑ j ∈ Finset.Icc 1 5, n.choose j =
      n + n.choose 2 + n.choose 3 + n.choose 4 + n.choose 5 := by
    rcases hn with rfl | rfl <;> decide
  rw [hsum]
  omega

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1
