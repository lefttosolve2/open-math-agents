import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

-- Credit: @walterreade

/-!
# Balanced antipodal-free valid 7-sets modulo even `N < 124`

We prove `OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H1` algebraically:
1. Using `Set.InjOn (2 * ·) A` (no antipodal pairs), we prove the Dawson-Sankoff / Bonferroni
   lower bounds for `3A` and `4A` together with `3 + 4 = 7` complement duality, yielding
   `714 + 6 * #U_ord + #Dead_ord ≤ 6 * N + 3 * #Q4` where `Q4 ⊆ U_ord` is the set of order-4
   difference pairs (`#Q4 ≤ 2`). This excludes every even `N ≤ 118`, leaving only `N = 120, 122`.
2. Parity counting on `E` and `O` gives `#L_ord ≤ 2 * (#E * (#E - 1) + #O * (#O - 1))`, which
   forces `#U_ord ≥ 6` when `{#E, #O} = {3, 4}`, excluding both `N = 120` and `N = 122`.
3. Translating by `1` if needed gives `#E = 2, #O = 5`.
   - For `N = 122`: `#Q4 = 0`, `#U_ord ≤ 2`, so the halved even difference set `S ⊆ ZMod 61`
     (`#S = 22`, `S = -S`) has at most 2 exit points under `×2`. Since `ord_61(2) = 60` and
     `2^30 = -1`, `S` is a nonzero multiple of `±{2^0, ..., 2^10}`, and a finite kernel check
     shows no 5-element Sidon subset of `ZMod 61` has all 20 differences in that set.
   - For `N = 120`: splitting `E` and `O` modulo 8 forces `#C0 = 6`, `#C4 = 6`, `#D2 = 10` with
     a unique mod-8 class `T` of size 3 whose 6 nonzero differences are closed under `×2` in
     `8 * ZMod 15`, which a 196-pair kernel check rules out.
-/

namespace OMA.P_Arxiv_2607_08366_H1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

section Core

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
    refine Finset.sum_subset (fun x hx => hP x (Multiset.mem_toFinset.1 hx)) fun x _ hx => ?_
    exact Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]; have := hle x; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    refine Finset.sum_subset (fun x hx => hP x (Multiset.mem_toFinset.1 hx)) fun x _ hx => ?_
    rw [Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)]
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
        simpa using congrArg (Nat.cast (R := ZMod N)) hx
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
  · rw [Multiset.count_eq_zero.2 fun h => hxA (hP x h),
      Multiset.count_eq_zero.2 fun h => hxA (hQ h)]

private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun P : Finset (ZMod N) => ∑ x ∈ P, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro P hP Q hQ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hP hQ
  have hmeq := multiset_eq_of_valid hv P.val (fun x hx => hP.1 hx) Q hQ.1
    (by simp [hP.2, hQ.2]) (by simpa [Finset.sum_val] using heq)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image fun P => ∑ x ∈ P, x) = (#A).choose k := by
  classical
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]

private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hmeq := multiset_eq_of_valid hv {a, b}
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
    {c, d} (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hcd]; simp)
    (by rw [Finset.sum_pair hcd]; simp [heq])
  have hca : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset (ZMod N)).val := by rw [← hmeq]; simp
    simpa using this
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

private lemma mul_two_eq_of_inj {N : ℕ} {A : Finset (ZMod N)}
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (h : 2 * a = 2 * b) : a = b :=
  hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h

private lemma uniq_diff_of_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    exfalso
    by_cases had : a = d
    · subst had
      exact hab (mul_two_eq_of_inj hinj ha hb (by linear_combination heq))
    · rcases sidon_of_valid hv hc hc ha hd had (by linear_combination -hsum) with
        ⟨h1, _⟩ | ⟨_, h1⟩
      · exact hab h1.symm
      · exact hab h1.symm
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

private lemma two_torsion_unique {N : ℕ} (hN : 0 < N) {x y : ZMod N}
    (hx : 2 * x = 0) (hy : 2 * y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  haveI : NeZero N := ⟨by omega⟩
  have key : ∀ z : ZMod N, 2 * z = 0 → z ≠ 0 → 2 * z.val = N := by
    intro z hz hz0
    have h1 : ((2 * z.val : ℕ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hz
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hlt := ZMod.val_lt z
    have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz0 ((ZMod.val_eq_zero z).mp h)
    rcases j with _ | _ | j
    · omega
    · omega
    · nlinarith
  apply ZMod.val_injective
  have := key x hx hx0
  have := key y hy hy0
  omega

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma even_card_of_swap_inv {N : ℕ} [NeZero N] (S : Finset (ZMod N × ZMod N))
    (hinv : ∀ p ∈ S, p.swap ∈ S ∧ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.1 hp1).2
    have h2 := (Finset.mem_filter.1 hp2).2
    omega
  have hcov : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have hvne : p.1.val ≠ p.2.val := fun hv => hne (ZMod.val_injective N hv)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩
      exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  refine ⟨#S1, ?_⟩
  rw [← hcov, Finset.card_union_of_disjoint hdj, heq,
    Finset.card_image_of_injective S1 Prod.swap_injective]

private lemma duality_sum {N : ℕ} (hN : 0 < N) {A X Y : Finset (ZMod N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ g ∈ X, ∃ M : Multiset (ZMod N), M.card = k1 ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum = g)
    (hY : ∀ g ∈ Y, ∃ M : Multiset (ZMod N), M.card = k2 ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum = g) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  let tot : ZMod N := ∑ x ∈ A, x
  let Y' := Y.image fun y => tot - y
  have hY'card : #Y' = #Y := Finset.card_image_of_injective Y fun a b hab => by
    linear_combination -hab
  let Sq := (A.powersetCard k1).image fun P => ∑ x ∈ P, x
  have hinter : X ∩ Y' ⊆ Sq := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨hgX, hgY'⟩
    rcases Finset.mem_image.1 hgY' with ⟨y, hyY, hyEq⟩
    obtain ⟨M1, hM1c, hM1A, hM1s⟩ := hX g hgX
    obtain ⟨M2, hM2c, hM2A, hM2s⟩ := hY y hyY
    have hmeq := multiset_eq_of_valid hv (M1 + M2)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hM1A x hx
        · exact hM2A x hx)
      A (Finset.Subset.refl A)
      (by rw [Multiset.card_add, hM1c, hM2c, hk])
      (by rw [Multiset.sum_add, hM1s, hM2s]; dsimp only [tot] at hyEq; linear_combination -hyEq)
    have hnodup : M1.Nodup := by
      have hnd : (M1 + M2).Nodup := hmeq ▸ A.nodup
      exact Multiset.nodup_of_le (Multiset.le_add_right M1 M2) hnd
    let P : Finset (ZMod N) := ⟨M1, hnodup⟩
    have hPsub : P ⊆ A := fun x hx => hM1A x hx
    have hPcard : #P = k1 := hM1c
    have hPsum : ∑ x ∈ P, x = g := by simpa [P, Finset.sum_val] using hM1s
    exact Finset.mem_image.2 ⟨P, Finset.mem_powersetCard.2 ⟨hPsub, hPcard⟩, hPsum⟩
  have h1 := Finset.card_union_add_card_inter X Y'
  have h2 : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
      _ = N := ZMod.card N
  have h3 : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #Sq := Finset.card_le_card hinter
      _ = (#A).choose k1 := card_powersetCard_sum hv k1
  omega

private lemma bonferroni_general {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (F : α → Finset β) (a b : ℕ)
    (hab : ∀ m : ℕ, a * m ≤ b + m * (m - 1)) :
    a * ∑ i ∈ I, #(F i) ≤ b * #(I.biUnion F) + ∑ p ∈ I.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  let U := I.biUnion F
  let deg : β → ℕ := fun x => #(I.filter fun i => x ∈ F i)
  have hS1 : ∑ i ∈ I, #(F i) = ∑ x ∈ U, deg x := by
    calc ∑ i ∈ I, #(F i)
        = ∑ i ∈ I, ∑ x ∈ U, (if x ∈ F i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem F hi), Finset.sum_const,
            smul_eq_mul, mul_one]
      _ = ∑ x ∈ U, ∑ i ∈ I, (if x ∈ F i then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ U, deg x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hS2 : ∑ p ∈ I.offDiag, #(F p.1 ∩ F p.2) = ∑ x ∈ U, deg x * (deg x - 1) := by
    calc ∑ p ∈ I.offDiag, #(F p.1 ∩ F p.2)
        = ∑ p ∈ I.offDiag, ∑ x ∈ U, (if x ∈ F p.1 ∩ F p.2 then 1 else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp1 : p.1 ∈ I := (Finset.mem_offDiag.1 hp).1
          have hsub : F p.1 ∩ F p.2 ⊆ U :=
            Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem F hp1)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
            Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ U, ∑ p ∈ I.offDiag, (if x ∈ F p.1 ∩ F p.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ U, deg x * (deg x - 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have heq : (I.offDiag.filter fun p => x ∈ F p.1 ∩ F p.2) =
              (I.filter fun i => x ∈ F i).offDiag := by
            ext ⟨i, j⟩
            simp [Finset.mem_offDiag, Finset.mem_inter, and_assoc, and_left_comm, and_comm]
          rw [heq, Finset.offDiag_card]
          dsimp only [deg]
          cases h : #(I.filter fun i => x ∈ F i) with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
  rw [hS1, hS2, Finset.mul_sum]
  calc ∑ x ∈ U, a * deg x
      ≤ ∑ x ∈ U, (b + deg x * (deg x - 1)) := Finset.sum_le_sum fun x _ => hab (deg x)
    _ = b * #U + ∑ x ∈ U, deg x * (deg x - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm #U b]

private lemma bonferroni_k3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (F : α → Finset β) :
    2 * ∑ i ∈ I, #(F i) ≤ 2 * #(I.biUnion F) + ∑ p ∈ I.offDiag, #(F p.1 ∩ F p.2) :=
  bonferroni_general I F 2 2 fun m => by
    rcases m with _ | _ | k
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]; nlinarith

private lemma bonferroni_k4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (F : α → Finset β) :
    4 * ∑ i ∈ I, #(F i) ≤ 6 * #(I.biUnion F) + ∑ p ∈ I.offDiag, #(F p.1 ∩ F p.2) :=
  bonferroni_general I F 4 6 fun m => by
    rcases m with _ | _ | _ | k
    · omega
    · omega
    · omega
    · simp only [Nat.add_sub_cancel]; nlinarith

end Core

section PairClique7

private def mask2Pairs7 : List (Nat × Nat) :=
  let masks := (List.range 7).flatMap fun i =>
    (List.range 7).filterMap fun j =>
      if i < j then some ((1 <<< i) ||| (1 <<< j)) else none
  masks.flatMap fun p =>
    masks.filterMap fun q =>
      if (p &&& q) == 0 then some (p, q) else none

private def compatMask (u v : Nat × Nat) : Bool :=
  u.1 != v.1 && u.2 != v.2 &&
  !(u.1 == v.2 && u.2 == v.1) &&
  (u.1 &&& v.2) != 0 && (v.1 &&& u.2) != 0 &&
  ((u.1 &&& v.1) == 0 || (u.2 &&& v.2) == 0)

private def vecAt (u : Nat × Nat) (i : Nat) : Int :=
  (if u.2.testBit i then 1 else 0) - (if u.1.testBit i then 1 else 0)

private def comboKills (a b c d : Nat × Nat) : Bool :=
  let ws := (List.range 7).map fun i => vecAt a i + vecAt b i - vecAt c i - vecAt d i
  (ws.any fun w => w != 0) && ((ws.all fun w => w ≤ 1) || (ws.all fun w => -1 ≤ w))

private def quadrupleKills (u0 u1 u2 u3 : Nat × Nat) : Bool :=
  comboKills u0 u1 u2 u3 || comboKills u0 u2 u1 u3 || comboKills u0 u3 u1 u2

private def clqLoop3 (a b : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | w :: r3 =>
    if compatMask a w && compatMask b w then
      quadrupleKills (3, 12) a b w && clqLoop3 a b r3
    else clqLoop3 a b r3

private def clqLoop2 (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | v :: r2 =>
    if compatMask a v then
      clqLoop3 a v r2 && clqLoop2 a r2
    else clqLoop2 a r2

private def clqLoop1 : List (Nat × Nat) → Bool
  | [] => true
  | u :: r1 => clqLoop2 u r1 && clqLoop1 r1

private def checkNo4Clique7 : Bool :=
  clqLoop1 (mask2Pairs7.filter fun u => compatMask (3, 12) u)

private theorem checkNo4Clique7_true : checkNo4Clique7 = true := by
  decide +kernel

private lemma mem_mask2Pairs7 {p q : Nat} (hp : p < 128) (hq : q < 128)
    (hcP : ((List.range 7).filter fun i => p.testBit i).length = 2)
    (hcQ : ((List.range 7).filter fun i => q.testBit i).length = 2)
    (hdj : (p &&& q) = 0) : (p, q) ∈ mask2Pairs7 := by
  have key : ∀ p : Nat, p < 128 →
      ((List.range 7).filter fun i => p.testBit i).length = 2 →
      p ∈ (List.range 7).flatMap fun i =>
        (List.range 7).filterMap fun j =>
          if i < j then some ((1 <<< i) ||| (1 <<< j)) else none := by
    decide +kernel
  have hp' := key p hp hcP
  have hq' := key q hq hcQ
  rw [mask2Pairs7, List.mem_flatMap]
  refine ⟨p, hp', ?_⟩
  rw [List.mem_filterMap]
  exact ⟨q, hq', by simp [hdj]⟩

private lemma checkNo4Clique7_sound {u v w : Nat × Nat}
    (hu : u ∈ mask2Pairs7) (hv : v ∈ mask2Pairs7) (hw : w ∈ mask2Pairs7)
    (h0u : compatMask (3, 12) u = true) (h0v : compatMask (3, 12) v = true)
    (h0w : compatMask (3, 12) w = true)
    (huv : compatMask u v = true) (huw : compatMask u w = true) (hvw : compatMask v w = true) :
    quadrupleKills (3, 12) u v w = true := by
  have hbc : ∀ x y : ℕ, (x == y) = (y == x) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have hne_c : ∀ x y : ℕ, (x != y) = (y != x) := fun x y => by
    simp only [bne, hbc x y]
  have hsym : ∀ a b : Nat × Nat, compatMask a b = compatMask b a := fun a b => by
    simp only [compatMask, hne_c a.1 b.1, hne_c a.2 b.2, hbc a.1 b.2, hbc a.2 b.1,
      Nat.and_comm a.1 b.2, Nat.and_comm b.1 a.2, Nat.and_comm a.1 b.1, Nat.and_comm a.2 b.2]
    cases (b.1 != a.1) <;> cases (b.2 != a.2) <;> cases (b.2 == a.1) <;> cases (b.1 == a.2) <;>
    cases ((b.2 &&& a.1) != 0) <;> cases ((a.2 &&& b.1) != 0) <;>
    cases ((b.1 &&& a.1) == 0) <;> cases ((b.2 &&& a.2) == 0) <;> rfl
  have hqk_perm : ∀ a b c : Nat × Nat,
      quadrupleKills (3, 12) a b c = quadrupleKills (3, 12) b a c ∧
      quadrupleKills (3, 12) a b c = quadrupleKills (3, 12) a c b := by
    intro a b c
    have hck_swap1 : ∀ x y z t, comboKills x y z t = comboKills x y t z := fun x y z t => by
      simp only [comboKills]
      have : ∀ i, vecAt x i + vecAt y i - vecAt z i - vecAt t i =
          vecAt x i + vecAt y i - vecAt t i - vecAt z i := fun i => by omega
      simp [this]
    simp only [quadrupleKills]
    constructor
    · rw [hck_swap1 (3, 12) a b c, hck_swap1 (3, 12) b a c, hck_swap1 (3, 12) c a b]
      cases comboKills (3, 12) a c b <;> cases comboKills (3, 12) b c a <;>
        cases comboKills (3, 12) c b a <;> rfl
    · rw [hck_swap1 (3, 12) a b c, hck_swap1 (3, 12) b a c, hck_swap1 (3, 12) c a b]
      cases comboKills (3, 12) a c b <;> cases comboKills (3, 12) b c a <;>
        cases comboKills (3, 12) c b a <;> rfl
  have hloop3 : ∀ (a b : Nat × Nat) (L : List (Nat × Nat)),
      clqLoop3 a b L = true →
      ∀ c ∈ L, compatMask a c = true → compatMask b c = true → quadrupleKills (3, 12) a b c = true := by
    intro a b L
    induction L with
    | nil => intro _ c hc; simp at hc
    | cons x r ih =>
      intro h c hc hac hbc'
      simp only [clqLoop3] at h
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hcr
      · simp only [hac, hbc', Bool.and_self, ↓reduceIte, Bool.and_eq_true] at h
        exact h.1
      · apply ih _ c hcr hac hbc'
        by_cases hx : (compatMask a x && compatMask b x) = true
        · simp only [hx, ↓reduceIte, Bool.and_eq_true] at h; exact h.2
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h; exact h
  have hloop2 : ∀ (a : Nat × Nat) (L : List (Nat × Nat)),
      clqLoop2 a L = true →
      ∀ b c, b ∈ L → c ∈ L → b ≠ c → compatMask a b = true → compatMask a c = true →
        compatMask b c = true → quadrupleKills (3, 12) a b c = true := by
    intro a L
    induction L with
    | nil => intro _ b _ hb; simp at hb
    | cons x r ih =>
      intro h b c hb hc hbc' hab hac hbc_c
      simp only [clqLoop2] at h
      simp only [List.mem_cons] at hb hc
      rcases hb with rfl | hbr <;> rcases hc with rfl | hcr
      · exact absurd rfl hbc'
      · simp only [hab, ↓reduceIte, Bool.and_eq_true] at h
        exact hloop3 a b r h.1 c hcr hac hbc_c
      · simp only [hac, ↓reduceIte, Bool.and_eq_true] at h
        have hq := hloop3 a c r h.1 b hbr hab (by rwa [hsym])
        exact (hqk_perm a c b).2 ▸ hq
      · apply ih _ b c hbr hcr hbc' hab hac hbc_c
        by_cases hx : compatMask a x = true
        · simp only [hx, ↓reduceIte, Bool.and_eq_true] at h; exact h.2
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h; exact h
  have hloop1 : ∀ (L : List (Nat × Nat)),
      clqLoop1 L = true →
      ∀ a b c, a ∈ L → b ∈ L → c ∈ L → a ≠ b → a ≠ c → b ≠ c →
        compatMask a b = true → compatMask a c = true → compatMask b c = true →
        quadrupleKills (3, 12) a b c = true := by
    intro L
    induction L with
    | nil => intro _ a _ _ ha; simp at ha
    | cons x r ih =>
      intro h a b c ha hb hc hab hac hbc' hab_c hac_c hbc_c
      simp only [clqLoop1, Bool.and_eq_true] at h
      simp only [List.mem_cons] at ha hb hc
      rcases ha with rfl | har <;> rcases hb with rfl | hbr <;> rcases hc with rfl | hcr
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hac
      · exact hloop2 a r h.1 b c hbr hcr hbc' hab_c hac_c hbc_c
      · exact absurd rfl hbc'
      · have hq := hloop2 b r h.1 a c har hcr hac (by rwa [hsym]) hbc_c hac_c
        exact (hqk_perm b a c).1 ▸ hq
      · have hq := hloop2 c r h.1 a b har hbr hab (by rwa [hsym]) (by rwa [hsym]) hab_c
        rw [(hqk_perm a b c).2, (hqk_perm a c b).1]
        exact (hqk_perm c a b).2 ▸ hq
      · exact ih h.2 a b c har hbr hcr hab hac hbc' hab_c hac_c hbc_c
  have hne_uv : u ≠ v := fun h => by subst h; simp [compatMask] at huv
  have hne_uw : u ≠ w := fun h => by subst h; simp [compatMask] at huw
  have hne_vw : v ≠ w := fun h => by subst h; simp [compatMask] at hvw
  exact hloop1 _ checkNo4Clique7_true u v w
    (List.mem_filter.2 ⟨hu, h0u⟩) (List.mem_filter.2 ⟨hv, h0v⟩) (List.mem_filter.2 ⟨hw, h0w⟩)
    hne_uv hne_uw hne_vw huv huw hvw

private lemma pair_cross_inter_norev {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N} {P1 Q1 P2 Q2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hd1 : Disjoint P1 Q1) (hd2 : Disjoint P2 Q2)
    (hs1 : (∑ x ∈ Q1, x) - (∑ x ∈ P1, x) = d)
    (hs2 : (∑ x ∈ Q2, x) - (∑ x ∈ P2, x) = d)
    (hne : (P1, Q1) ≠ (P2, Q2))
    (hnorev : ¬ (P1 = Q2 ∧ Q1 = P2)) :
    P1 ≠ P2 ∧ Q1 ≠ Q2 ∧ ¬ (P1 = Q2 ∧ Q1 = P2) ∧
    ¬ Disjoint P1 Q2 ∧ ¬ Disjoint P2 Q1 ∧
    (Disjoint P1 P2 ∨ Disjoint Q1 Q2) := by
  classical
  rw [Finset.mem_powersetCard] at hP1 hQ1 hP2 hQ2
  have hP12 : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    exact hne (Prod.ext rfl (subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hQ1)
      (Finset.mem_powersetCard.2 hQ2) hq))
  have hQ12 : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    exact hne (Prod.ext (subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hP1)
      (Finset.mem_powersetCard.2 hP2) hp) rfl)
  have hcross1 : ¬ Disjoint P1 Q2 := by
    intro hdj
    have hmeq := multiset_eq_of_valid hv (P2.val + Q1.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP2.1 hx
        · exact hQ1.1 hx)
      (P1 ∪ Q2) (Finset.union_subset hP1.1 hQ2.1)
      (by rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2])
      (by rw [Finset.sum_union hdj, Multiset.sum_add]
          have h1 : P2.val.sum = ∑ x ∈ P2, x := Finset.sum_val P2
          have h2 : Q1.val.sum = ∑ x ∈ Q1, x := Finset.sum_val Q1
          rw [h1, h2]; linear_combination hs1 - hs2)
    have hsub : P1 ⊆ P2 := by
      intro x hx
      have hx' : x ∈ P2.val + Q1.val := by rw [hmeq]; exact Finset.mem_union_left Q2 hx
      rw [Multiset.mem_add] at hx'
      exact hx'.resolve_right (Finset.disjoint_left.1 hd1 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP1.2, hP2.2]))
  have hcross2 : ¬ Disjoint P2 Q1 := by
    intro hdj
    have hmeq := multiset_eq_of_valid hv (P1.val + Q2.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP1.1 hx
        · exact hQ2.1 hx)
      (P2 ∪ Q1) (Finset.union_subset hP2.1 hQ1.1)
      (by rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2])
      (by rw [Finset.sum_union hdj, Multiset.sum_add]
          have h1 : P1.val.sum = ∑ x ∈ P1, x := Finset.sum_val P1
          have h2 : Q2.val.sum = ∑ x ∈ Q2, x := Finset.sum_val Q2
          rw [h1, h2]; linear_combination hs2 - hs1)
    have hsub : P2 ⊆ P1 := by
      intro x hx
      have hx' : x ∈ P1.val + Q2.val := by rw [hmeq]; exact Finset.mem_union_left Q1 hx
      rw [Multiset.mem_add] at hx'
      exact hx'.resolve_right (Finset.disjoint_left.1 hd2 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP2.2, hP1.2])).symm
  have hnoswap : Disjoint P1 P2 ∨ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases Finset.not_disjoint_iff.1 h.1 with ⟨a, ha1, ha2⟩
    rcases Finset.not_disjoint_iff.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hba, hP1eq⟩ := pair_eq_of_mem_of_card_two hP1.2 ha1
    obtain ⟨c, hca, hP2eq⟩ := pair_eq_of_mem_of_card_two hP2.2 ha2
    obtain ⟨v, hvu, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1.2 hu1
    obtain ⟨w, hwu, hQ2eq⟩ := pair_eq_of_mem_of_card_two hQ2.2 hu2
    have hb1 : b ∈ P1 := by rw [hP1eq]; simp
    have hc2 : c ∈ P2 := by rw [hP2eq]; simp
    have hbc : b ≠ c := fun heq => hP12 (by rw [hP1eq, hP2eq, heq])
    have hbw : b = w := by
      rcases Finset.not_disjoint_iff.1 hcross1 with ⟨x, hx1, hx2⟩
      rw [hP1eq] at hx1; rw [hQ2eq] at hx2; simp at hx1 hx2
      rcases hx1 with rfl | rfl
      · exact absurd (by rw [hQ2eq]; simp [hx2]) (Finset.disjoint_left.1 hd2 ha2)
      · rcases hx2 with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 hd1 hb1)
        · rfl
    have hcv : c = v := by
      rcases Finset.not_disjoint_iff.1 hcross2 with ⟨x, hx2, hx1⟩
      rw [hP2eq] at hx2; rw [hQ1eq] at hx1; simp at hx1 hx2
      rcases hx2 with rfl | rfl
      · exact absurd (by rw [hQ1eq]; simp [hx1]) (Finset.disjoint_left.1 hd1 ha1)
      · rcases hx1 with rfl | rfl
        · exact absurd hu2 (Finset.disjoint_left.1 hd2 hc2)
        · rfl
    rw [hP1eq, hQ1eq, Finset.sum_pair hba.symm, Finset.sum_pair hvu.symm, ← hcv] at hs1
    rw [hP2eq, hQ2eq, Finset.sum_pair hca.symm, Finset.sum_pair hwu.symm, ← hbw] at hs2
    have h2 : 2 * c = 2 * b := by linear_combination hs1 - hs2
    exact hbc (mul_two_eq_of_inj hinj (hP2.1 hc2) (hP1.1 hb1) h2).symm
  exact ⟨hP12, hQ12, hnorev, hcross1, hcross2, hnoswap⟩

private def finsetToMask7 (S : Finset (Fin 7)) : Nat :=
  ∑ i ∈ S, (1 <<< i.val)

private lemma testBit_add_of_and_eq_zero :
    ∀ t a b : Nat, (a &&& b) = 0 → (a + b).testBit t = (a.testBit t || b.testBit t) := by
  intro t
  induction t with
  | zero =>
    intro a b hab
    have h0 := congrArg (fun n => n.testBit 0) hab
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all <;> omega
  | succ t ih =>
    intro a b hab
    have h0 := congrArg (fun n => n.testBit 0) hab
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
    have hmod : a % 2 + b % 2 ≤ 1 := by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hand2 : (a / 2 &&& b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have hj := congrArg (fun n => n.testBit (j + 1)) hab
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hj
      rw [Nat.testBit_and, Nat.zero_testBit]; exact hj
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    exact ih (a / 2) (b / 2) hand2

private lemma testBit_finsetToMask7 (S : Finset (Fin 7)) (k : Nat) :
    (finsetToMask7 S).testBit k = decide (∃ i ∈ S, i.val = k) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [finsetToMask7]
  | insert a s ha ih =>
    rw [finsetToMask7, Finset.sum_insert ha]
    change ((1 <<< a.val) + finsetToMask7 s).testBit k = _
    have hdisj : ((1 <<< a.val) &&& finsetToMask7 s) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_and, Nat.zero_testBit, ih t, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases ht : a.val = t
      · subst ht
        have : ¬ ∃ i ∈ s, i.val = a.val := by
          rintro ⟨i, his, hi⟩; exact ha ((Fin.ext hi) ▸ his)
        simp [this]
      · simp [ht]
    rw [testBit_add_of_and_eq_zero k _ _ hdisj, ih k, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hk : a.val = k
    · subst hk
      have hnot : ¬ ∃ i ∈ s, i.val = a.val := by
        rintro ⟨i, his, hi⟩; exact ha ((Fin.ext hi) ▸ his)
      simp [hnot]
    · simp [hk]

private lemma finsetToMask7_lt (S : Finset (Fin 7)) : finsetToMask7 S < 128 := by
  have h1 : finsetToMask7 S ≤ ∑ i : Fin 7, (1 <<< i.val) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 : (∑ i : Fin 7, (1 <<< i.val)) = 127 := by decide
  omega

private lemma finsetToMask7_inj : Function.Injective finsetToMask7 := by
  intro S T h
  ext i
  have hb := congrArg (fun n => n.testBit i.val) h
  rw [testBit_finsetToMask7, testBit_finsetToMask7] at hb
  have hS : (∃ j ∈ S, j.val = i.val) ↔ i ∈ S :=
    ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hT : (∃ j ∈ T, j.val = i.val) ↔ i ∈ T :=
    ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  simpa [hS, hT] using hb

private lemma finsetToMask7_and_eq_zero (S T : Finset (Fin 7)) :
    (finsetToMask7 S &&& finsetToMask7 T) = 0 ↔ Disjoint S T := by
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have hb := congrArg (fun n => n.testBit i.val) h
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_finsetToMask7, testBit_finsetToMask7] at hb
    have h1 : ∃ j ∈ S, j.val = i.val := ⟨i, hiS, rfl⟩
    have h2 : ∃ j ∈ T, j.val = i.val := ⟨i, hiT, rfl⟩
    simp [h1, h2] at hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_finsetToMask7, testBit_finsetToMask7]
    by_cases h1 : ∃ i ∈ S, i.val = k
    · rcases h1 with ⟨i, hiS, rfl⟩
      have h2 : ¬ ∃ j ∈ T, j.val = i.val := by
        rintro ⟨j, hjT, hj⟩
        exact Finset.disjoint_left.1 h hiS ((Fin.ext hj) ▸ hjT)
      simp [h2]
    · simp [h1]

private lemma finsetToMask7_filter_len (S : Finset (Fin 7)) :
    ((List.range 7).filter fun i => (finsetToMask7 S).testBit i).length = #S := by
  have h1 : ((List.range 7).filter fun i => (finsetToMask7 S).testBit i).length =
      ((List.finRange 7).filter fun i : Fin 7 => decide (i ∈ S)).length := by
    have hmap : List.range 7 = (List.finRange 7).map Fin.val := by decide
    rw [hmap, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    rw [Function.comp_apply, testBit_finsetToMask7]
    have : (∃ j ∈ S, j.val = i.val) ↔ i ∈ S :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp [this]
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin 7 => i ∈ S).card = #S := by simp
  rw [← h2]
  have hu : (Finset.univ : Finset (Fin 7)).val = ↑(List.finRange 7) := rfl
  simp [Finset.card, Finset.filter, hu]

private lemma no_combo_kills_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (f : Fin 7 → ZMod N) (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ A)
    {d : ZMod N}
    {P0 Q0 P1 Q1 P2 Q2 P3 Q3 : Finset (Fin 7)}
    (hs0 : (∑ i ∈ Q0, f i) - (∑ i ∈ P0, f i) = d)
    (hs1 : (∑ i ∈ Q1, f i) - (∑ i ∈ P1, f i) = d)
    (hs2 : (∑ i ∈ Q2, f i) - (∑ i ∈ P2, f i) = d)
    (hs3 : (∑ i ∈ Q3, f i) - (∑ i ∈ P3, f i) = d)
    (hc0 : #P0 = #Q0) (hc1 : #P1 = #Q1) (hc2 : #P2 = #Q2) (hc3 : #P3 = #Q3)
    (hk : comboKills (finsetToMask7 P0, finsetToMask7 Q0) (finsetToMask7 P1, finsetToMask7 Q1)
      (finsetToMask7 P2, finsetToMask7 Q2) (finsetToMask7 P3, finsetToMask7 Q3) = true) : False := by
  classical
  let m : Fin 4 → Nat × Nat := ![
    (finsetToMask7 P0, finsetToMask7 Q0),
    (finsetToMask7 P1, finsetToMask7 Q1),
    (finsetToMask7 P2, finsetToMask7 Q2),
    (finsetToMask7 P3, finsetToMask7 Q3)]
  let w : Fin 7 → ℤ := fun i =>
    vecAt (m 0) i.val + vecAt (m 1) i.val - vecAt (m 2) i.val - vecAt (m 3) i.val
  have hvec : ∀ (P Q : Finset (Fin 7)) (i : Fin 7),
      vecAt (finsetToMask7 P, finsetToMask7 Q) i.val =
        (if i ∈ Q then (1 : ℤ) else 0) - (if i ∈ P then 1 else 0) := by
    intro P Q i
    simp only [vecAt, testBit_finsetToMask7]
    have hP : (∃ j ∈ P, j.val = i.val) ↔ i ∈ P :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hQ : (∃ j ∈ Q, j.val = i.val) ↔ i ∈ Q :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp [hP, hQ]
  have hw_sum0 : ∑ i : Fin 7, w i = 0 := by
    have hsub : ∀ (P Q : Finset (Fin 7)), #P = #Q →
        ∑ i : Fin 7, vecAt (finsetToMask7 P, finsetToMask7 Q) i.val = 0 := by
      intro P Q hPQ
      simp_rw [hvec P Q]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin 7, if i ∈ Q then (1 : ℤ) else 0) = (#Q : ℤ) := by simp
      have h2 : (∑ i : Fin 7, if i ∈ P then (1 : ℤ) else 0) = (#P : ℤ) := by simp
      omega
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, m, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hsub P0 Q0 hc0, hsub P1 Q1 hc1, hsub P2 Q2 hc2, hsub P3 Q3 hc3]
    omega
  have hw_zmod0 : ∑ i : Fin 7, (w i : ZMod N) * f i = 0 := by
    have hsub : ∀ (P Q : Finset (Fin 7)),
        ∑ i : Fin 7, ((vecAt (finsetToMask7 P, finsetToMask7 Q) i.val : ℤ) : ZMod N) * f i =
          (∑ i ∈ Q, f i) - (∑ i ∈ P, f i) := by
      intro P Q
      simp_rw [hvec P Q]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      · simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
    have hsplit : ∀ i : Fin 7, (w i : ZMod N) * f i =
        ((vecAt (m 0) i.val : ℤ) : ZMod N) * f i +
        ((vecAt (m 1) i.val : ℤ) : ZMod N) * f i -
        ((vecAt (m 2) i.val : ℤ) : ZMod N) * f i -
        ((vecAt (m 3) i.val : ℤ) : ZMod N) * f i := by
      intro i; dsimp only [w]; push_cast; ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    dsimp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsub P0 Q0, hsub P1 Q1, hsub P2 Q2, hsub P3 Q3, hs0, hs1, hs2, hs3]
    ring
  -- Extract nonzero and boundedness from comboKills
  simp only [comboKills, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_map, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨_, ⟨k, hk7, rfl⟩, hwk⟩, hbd⟩ := hk
  have hne : ∃ i : Fin 7, w i ≠ 0 := ⟨⟨k, hk7⟩, hwk⟩
  have hkill : ∀ (v : Fin 7 → ℤ), (∑ i : Fin 7, v i = 0) →
      (∑ i : Fin 7, (v i : ZMod N) * f i = 0) → (∃ i, v i ≠ 0) → (∀ i, v i ≤ 1) → False := by
    intro v hv0 hvz hvne hvle
    let Q : Finset (ZMod N) := (Finset.univ.filter fun i : Fin 7 => v i = 1).image f
    let P : Multiset (ZMod N) :=
      ∑ i : Fin 7, Multiset.replicate (Int.toNat (-v i)) (f i)
    have hQsub : Q ⊆ A := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hf_mem i
    have hPsub : ∀ x ∈ P, x ∈ A := by
      have hmem_sum : ∀ (s : Finset (Fin 7)) (g : Fin 7 → Multiset (ZMod N)) (x : ZMod N),
          x ∈ ∑ i ∈ s, g i → ∃ i ∈ s, x ∈ g i := by
        intro s g x
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Multiset.mem_add]
          rintro (h | h)
          · exact ⟨a, Finset.mem_insert_self a t, h⟩
          · rcases ih h with ⟨i, hi, hxi⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
      intro x hx
      rcases hmem_sum Finset.univ _ x hx with ⟨i, _, hi⟩
      rw [Multiset.mem_replicate] at hi
      exact hi.2 ▸ hf_mem i
    have hpos_neg : ∀ i : Fin 7,
        (if v i = 1 then (1 : ℤ) else 0) - (Int.toNat (-v i) : ℤ) = v i := by
      intro i; have := hvle i; split_ifs <;> omega
    have hcard : P.card = #Q := by
      have hPc : P.card = ∑ i : Fin 7, Int.toNat (-v i) := by
        simp [P, map_sum, Multiset.card_replicate]
      have hQc : #Q = #(Finset.univ.filter fun i : Fin 7 => v i = 1) :=
        Finset.card_image_of_injective _ hf_inj
      have hsum_z : (∑ i : Fin 7, if v i = 1 then (1 : ℤ) else 0) -
          (∑ i : Fin 7, (Int.toNat (-v i) : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_congr rfl fun i _ => hpos_neg i).trans hv0
      have hq_z : (∑ i : Fin 7, if v i = 1 then (1 : ℤ) else 0) = (#Q : ℤ) := by
        rw [hQc]; simp
      have hp_z : (∑ i : Fin 7, (Int.toNat (-v i) : ℤ)) = (P.card : ℤ) := by
        rw [hPc]; push_cast; rfl
      omega
    have hsum : P.sum = ∑ x ∈ Q, x := by
      have hPs : P.sum = ∑ i : Fin 7, ((Int.toNat (-v i) : ℕ) : ZMod N) * f i := by
        have hsum_ms : ∀ (s : Finset (Fin 7)) (g : Fin 7 → Multiset (ZMod N)),
            (∑ i ∈ s, g i).sum = ∑ i ∈ s, (g i).sum := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]
        rw [show P.sum = ∑ i : Fin 7, (Multiset.replicate (Int.toNat (-v i)) (f i)).sum from
          hsum_ms Finset.univ _]
        simp [Multiset.sum_replicate, nsmul_eq_mul]
      have hQs : ∑ x ∈ Q, x = ∑ i : Fin 7, (if v i = 1 then (1 : ZMod N) else 0) * f i := by
        rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
        simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      have hdiff : (∑ x ∈ Q, x) - P.sum = ∑ i : Fin 7, (v i : ZMod N) * f i := by
        rw [hQs, hPs, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrArg (Int.cast (R := ZMod N)) (hpos_neg i)
        push_cast at this
        have hi : (if v i = 1 then (1 : ZMod N) else 0) - ((Int.toNat (-v i) : ℕ) : ZMod N) =
            (v i : ZMod N) := by
          split_ifs at this ⊢ <;> simpa using this
        linear_combination f i * hi
      rw [hvz] at hdiff
      linear_combination -hdiff
    have hmeq := multiset_eq_of_valid hv P hPsub Q hQsub hcard hsum
    rcases hvne with ⟨i0, hi0⟩
    have hcnt : P.count (f i0) = Q.val.count (f i0) := by rw [hmeq]
    have hPc : P.count (f i0) = Int.toNat (-v i0) := by
      rw [show P.count (f i0) = ∑ i : Fin 7, (Multiset.replicate (Int.toNat (-v i)) (f i)).count (f i0) by
        simp [P, Multiset.count_sum']]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hji; rw [Multiset.count_replicate]; simp [hf_inj.ne hji]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hQc : Q.val.count (f i0) = if v i0 = 1 then 1 else 0 := by
      by_cases h1 : v i0 = 1
      · have hm : f i0 ∈ Q := Finset.mem_image.2 ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
        rw [if_pos h1, Multiset.count_eq_one_of_mem Q.nodup hm]
      · have hm : f i0 ∉ Q := by
          intro h; rcases Finset.mem_image.1 h with ⟨j, hj, hfj⟩
          have := hf_inj hfj; subst this
          exact h1 (Finset.mem_filter.1 hj).2
        rw [if_neg h1, Multiset.count_eq_zero.2 hm]
    rw [hPc, hQc] at hcnt
    have := hvle i0
    split_ifs at hcnt <;> omega
  rcases hbd with hle1 | hge1
  · exact hkill w hw_sum0 hw_zmod0 hne fun i => hle1 _ ⟨i.val, i.isLt, rfl⟩
  · exact hkill (fun i => -w i)
      (by simp [Finset.sum_neg_distrib, hw_sum0])
      (by simp [Finset.sum_neg_distrib, hw_zmod0])
      (by rcases hne with ⟨i, hi⟩; exact ⟨i, by omega⟩)
      (fun i => by have h1 : -1 ≤ w i := hge1 _ ⟨i.val, i.isLt, rfl⟩; omega)

private lemma card_pairs_le_three_card7 {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 7)
    {d : ZMod N} (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ pq ∈ S, pq.1 ∈ A.powersetCard 2 ∧ pq.2 ∈ A.powersetCard 2 ∧
      Disjoint pq.1 pq.2 ∧ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d)
    (hnorev : ∀ pq1 ∈ S, ∀ pq2 ∈ S, ¬ (pq1.1 = pq2.2 ∧ pq1.2 = pq2.1)) :
    #S ≤ 3 := by
  classical
  by_contra h4
  have hS4 : 4 ≤ #S := by omega
  obtain ⟨pq0, hpq0, hS3⟩ : ∃ pq0 ∈ S, 3 ≤ #(S.erase pq0) := by
    obtain ⟨pq0, hpq0⟩ := Finset.card_pos.1 (by omega : 0 < #S)
    exact ⟨pq0, hpq0, by rw [Finset.card_erase_of_mem hpq0]; omega⟩
  obtain ⟨pq1, hpq1', hS2⟩ : ∃ pq1 ∈ S.erase pq0, 2 ≤ #((S.erase pq0).erase pq1) := by
    obtain ⟨pq1, hpq1⟩ := Finset.card_pos.1 (by omega : 0 < #(S.erase pq0))
    exact ⟨pq1, hpq1, by rw [Finset.card_erase_of_mem hpq1]; omega⟩
  obtain ⟨pq2, hpq2', hS1⟩ : ∃ pq2 ∈ (S.erase pq0).erase pq1, 1 ≤ #(((S.erase pq0).erase pq1).erase pq2) := by
    obtain ⟨pq2, hpq2⟩ := Finset.card_pos.1 (by omega : 0 < #((S.erase pq0).erase pq1))
    exact ⟨pq2, hpq2, by rw [Finset.card_erase_of_mem hpq2]; omega⟩
  obtain ⟨pq3, hpq3'⟩ := Finset.card_pos.1 (by omega : 0 < #(((S.erase pq0).erase pq1).erase pq2))
  have hpq1 : pq1 ∈ S := (Finset.mem_erase.1 hpq1').2
  have h10 : pq1 ≠ pq0 := (Finset.mem_erase.1 hpq1').1
  have hpq2 : pq2 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hpq2').2).2
  have h21 : pq2 ≠ pq1 := (Finset.mem_erase.1 hpq2').1
  have h20 : pq2 ≠ pq0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hpq2').2).1
  have hpq3 : pq3 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hpq3').2).2).2
  have h32 : pq3 ≠ pq2 := (Finset.mem_erase.1 hpq3').1
  have h31 : pq3 ≠ pq1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hpq3').2).1
  have h30 : pq3 ≠ pq0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hpq3').2).2).1
  -- Build a bijection f : Fin 7 → ZMod N onto A sending {0, 1} to pq0.1 and {2, 3} to pq0.2
  have h0 := hS pq0 hpq0
  have hP0s := Finset.mem_powersetCard.1 h0.1
  have hQ0s := Finset.mem_powersetCard.1 h0.2.1
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 (by omega : 0 < #pq0.1)
  obtain ⟨a1, ha10, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0s.2 ha0
  obtain ⟨a2, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #pq0.2)
  obtain ⟨a3, ha32, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0s.2 ha2
  let R := A \ (pq0.1 ∪ pq0.2)
  have hUsub : pq0.1 ∪ pq0.2 ⊆ A := Finset.union_subset hP0s.1 hQ0s.1
  have hRcard : #R = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_union_of_disjoint h0.2.2.1, hA, hP0s.2, hQ0s.2] at h
    exact Nat.add_right_cancel (h.trans (by omega))
  obtain ⟨a4, ha4R⟩ := Finset.card_pos.1 (by omega : 0 < #R)
  have hR2 : #(R.erase a4) = 2 := by rw [Finset.card_erase_of_mem ha4R, hRcard]
  obtain ⟨a5, ha5R⟩ := Finset.card_pos.1 (by omega : 0 < #(R.erase a4))
  obtain ⟨a6, ha65, hR2eq⟩ := pair_eq_of_mem_of_card_two hR2 ha5R
  let f : Fin 7 → ZMod N := ![a0, a1, a2, a3, a4, a5, a6]
  have hf_mem : ∀ i : Fin 7, f i ∈ A := by
    intro i
    fin_cases i <;> dsimp [f]
    · exact hP0s.1 ha0
    · exact hP0s.1 (by rw [hP0eq]; simp)
    · exact hQ0s.1 ha2
    · exact hQ0s.1 (by rw [hQ0eq]; simp)
    · exact (Finset.mem_sdiff.1 ha4R).1
    · exact (Finset.mem_sdiff.1 (Finset.mem_erase.1 ha5R).2).1
    · exact (Finset.mem_sdiff.1 (Finset.mem_erase.1 (by rw [hR2eq]; simp)).2).1
  have hf_inj : Function.Injective f := by
    have hdisj := h0.2.2.1
    have ha1P : a1 ∈ pq0.1 := by rw [hP0eq]; simp
    have ha3Q : a3 ∈ pq0.2 := by rw [hQ0eq]; simp
    have ha5_mem : a5 ∈ R := (Finset.mem_erase.1 ha5R).2
    have ha6_mem : a6 ∈ R := (Finset.mem_erase.1 (by rw [hR2eq]; simp)).2
    have ha54 : a5 ≠ a4 := (Finset.mem_erase.1 ha5R).1
    have ha64 : a6 ≠ a4 := (Finset.mem_erase.1 (by rw [hR2eq]; simp)).1
    have hnePQ : ∀ x ∈ pq0.1, ∀ y ∈ pq0.2, x ≠ y := fun x hx y hy h =>
      Finset.disjoint_left.1 hdisj hx (h ▸ hy)
    have hneRP : ∀ x ∈ pq0.1, ∀ y ∈ R, x ≠ y := fun x hx y hy h =>
      (Finset.mem_sdiff.1 hy).2 (Finset.mem_union_left _ (h ▸ hx))
    have hneRQ : ∀ x ∈ pq0.2, ∀ y ∈ R, x ≠ y := fun x hx y hy h =>
      (Finset.mem_sdiff.1 hy).2 (Finset.mem_union_right _ (h ▸ hx))
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hij ⊢
    all_goals first
      | rfl
      | exact absurd hij ha10.symm
      | exact absurd hij ha10
      | exact absurd hij ha32.symm
      | exact absurd hij ha32
      | exact absurd hij ha54.symm
      | exact absurd hij ha54
      | exact absurd hij ha64.symm
      | exact absurd hij ha64
      | exact absurd hij ha65.symm
      | exact absurd hij ha65
      | exact absurd hij (hnePQ _ ha0 _ ha2)
      | exact absurd hij (hnePQ _ ha0 _ ha2).symm
      | exact absurd hij (hnePQ _ ha0 _ ha3Q)
      | exact absurd hij (hnePQ _ ha0 _ ha3Q).symm
      | exact absurd hij (hnePQ _ ha1P _ ha2)
      | exact absurd hij (hnePQ _ ha1P _ ha2).symm
      | exact absurd hij (hnePQ _ ha1P _ ha3Q)
      | exact absurd hij (hnePQ _ ha1P _ ha3Q).symm
      | exact absurd hij (hneRP _ ha0 _ ha4R)
      | exact absurd hij (hneRP _ ha0 _ ha4R).symm
      | exact absurd hij (hneRP _ ha0 _ ha5_mem)
      | exact absurd hij (hneRP _ ha0 _ ha5_mem).symm
      | exact absurd hij (hneRP _ ha0 _ ha6_mem)
      | exact absurd hij (hneRP _ ha0 _ ha6_mem).symm
      | exact absurd hij (hneRP _ ha1P _ ha4R)
      | exact absurd hij (hneRP _ ha1P _ ha4R).symm
      | exact absurd hij (hneRP _ ha1P _ ha5_mem)
      | exact absurd hij (hneRP _ ha1P _ ha5_mem).symm
      | exact absurd hij (hneRP _ ha1P _ ha6_mem)
      | exact absurd hij (hneRP _ ha1P _ ha6_mem).symm
      | exact absurd hij (hneRQ _ ha2 _ ha4R)
      | exact absurd hij (hneRQ _ ha2 _ ha4R).symm
      | exact absurd hij (hneRQ _ ha2 _ ha5_mem)
      | exact absurd hij (hneRQ _ ha2 _ ha5_mem).symm
      | exact absurd hij (hneRQ _ ha2 _ ha6_mem)
      | exact absurd hij (hneRQ _ ha2 _ ha6_mem).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha4R)
      | exact absurd hij (hneRQ _ ha3Q _ ha4R).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha5_mem)
      | exact absurd hij (hneRQ _ ha3Q _ ha5_mem).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha6_mem)
      | exact absurd hij (hneRQ _ ha3Q _ ha6_mem).symm
  have hf_img : Finset.univ.image f = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hf_mem i
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hA]
  -- Pull back any subset B ⊆ A to Finset (Fin 7)
  let pb : Finset (ZMod N) → Finset (Fin 7) := fun B => Finset.univ.filter fun i => f i ∈ B
  have hpb_img : ∀ B, B ⊆ A → (pb B).image f = B := by
    intro B hBA
    ext x
    simp only [pb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have hxA : x ∈ Finset.univ.image f := hf_img.symm ▸ hBA hx
      rcases Finset.mem_image.1 hxA with ⟨i, _, rfl⟩
      exact ⟨i, hx, rfl⟩
  have hpb_card : ∀ B, B ⊆ A → #(pb B) = #B := fun B hBA => by
    rw [← Finset.card_image_of_injective (pb B) hf_inj, hpb_img B hBA]
  have hpb_sum : ∀ B, B ⊆ A → ∑ i ∈ pb B, f i = ∑ x ∈ B, x := fun B hBA => by
    conv_rhs => rw [← hpb_img B hBA]
    exact (Finset.sum_image (f := id) (fun a _ b _ h => hf_inj h)).symm
  have hpb_disj : ∀ B C, B ⊆ A → C ⊆ A → (Disjoint (pb B) (pb C) ↔ Disjoint B C) := by
    intro B C hBA hCA
    constructor
    · intro h
      rw [Finset.disjoint_left]
      intro x hxB hxC
      have hxA : x ∈ Finset.univ.image f := hf_img.symm ▸ hBA hxB
      rcases Finset.mem_image.1 hxA with ⟨i, _, rfl⟩
      exact Finset.disjoint_left.1 h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxB⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxC⟩)
    · intro h
      rw [Finset.disjoint_left]
      intro i hiB hiC
      exact Finset.disjoint_left.1 h (Finset.mem_filter.1 hiB).2 (Finset.mem_filter.1 hiC).2
  have hpb_eq : ∀ B C, B ⊆ A → C ⊆ A → (pb B = pb C ↔ B = C) := by
    intro B C hBA hCA
    exact ⟨fun h => by rw [← hpb_img B hBA, ← hpb_img C hCA, h], fun h => by rw [h]⟩
  -- Pull back the four pairs
  let P0 := pb pq0.1; let Q0 := pb pq0.2
  let P1 := pb pq1.1; let Q1 := pb pq1.2
  let P2 := pb pq2.1; let Q2 := pb pq2.2
  let P3 := pb pq3.1; let Q3 := pb pq3.2
  have hP0_eq : P0 = {0, 1} := by
    ext i
    simp only [P0, pb, Finset.mem_filter, Finset.mem_univ, true_and, hP0eq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      rcases hi with hi | hi
      · left; exact hf_inj hi
      · right; exact hf_inj hi
    · rintro (rfl | rfl) <;> simp [f]
  have hQ0_eq : Q0 = {2, 3} := by
    ext i
    simp only [Q0, pb, Finset.mem_filter, Finset.mem_univ, true_and, hQ0eq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      rcases hi with hi | hi
      · left; exact hf_inj hi
      · right; exact hf_inj hi
    · rintro (rfl | rfl) <;> simp [f]
  have hm0_eq : (finsetToMask7 P0, finsetToMask7 Q0) = (3, 12) := by
    rw [hP0_eq, hQ0_eq]; decide
  have hmem_m : ∀ pq ∈ S, (finsetToMask7 (pb pq.1), finsetToMask7 (pb pq.2)) ∈ mask2Pairs7 := by
    intro pq hpq
    have h := hS pq hpq
    have h1 := Finset.mem_powersetCard.1 h.1
    have h2 := Finset.mem_powersetCard.1 h.2.1
    refine mem_mask2Pairs7 (finsetToMask7_lt _) (finsetToMask7_lt _) ?_ ?_ ?_
    · rw [finsetToMask7_filter_len, hpb_card _ h1.1, h1.2]
    · rw [finsetToMask7_filter_len, hpb_card _ h2.1, h2.2]
    · exact (finsetToMask7_and_eq_zero _ _).2 ((hpb_disj _ _ h1.1 h2.1).2 h.2.2.1)
  have hcompat : ∀ pqA ∈ S, ∀ pqB ∈ S, pqA ≠ pqB →
      compatMask (finsetToMask7 (pb pqA.1), finsetToMask7 (pb pqA.2))
        (finsetToMask7 (pb pqB.1), finsetToMask7 (pb pqB.2)) = true := by
    intro pqA hA' pqB hB' hne
    have ha := hS pqA hA'
    have hb := hS pqB hB'
    have hci := pair_cross_inter_norev hv hinj ha.1 ha.2.1 hb.1 hb.2.1 ha.2.2.1 hb.2.2.1
      ha.2.2.2 hb.2.2.2 hne (hnorev pqA hA' pqB hB')
    have hA1 := (Finset.mem_powersetCard.1 ha.1).1
    have hA2 := (Finset.mem_powersetCard.1 ha.2.1).1
    have hB1 := (Finset.mem_powersetCard.1 hb.1).1
    have hB2 := (Finset.mem_powersetCard.1 hb.2.1).1
    simp only [compatMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h; exact hci.1 ((hpb_eq _ _ hA1 hB1).1 (finsetToMask7_inj h))
    · intro h; exact hci.2.1 ((hpb_eq _ _ hA2 hB2).1 (finsetToMask7_inj h))
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hc; push_neg at hc
      exact hci.2.2.1 ⟨(hpb_eq _ _ hA1 hB2).1 (finsetToMask7_inj hc.1),
        (hpb_eq _ _ hA2 hB1).1 (finsetToMask7_inj hc.2)⟩
    · intro h; exact hci.2.2.2.1 ((hpb_disj _ _ hA1 hB2).1 ((finsetToMask7_and_eq_zero _ _).1 h))
    · intro h; exact hci.2.2.2.2.1 ((hpb_disj _ _ hB1 hA2).1 ((finsetToMask7_and_eq_zero _ _).1 h))
    · rcases hci.2.2.2.2.2 with hd | hd
      · left; exact (finsetToMask7_and_eq_zero _ _).2 ((hpb_disj _ _ hA1 hB1).2 hd)
      · right; exact (finsetToMask7_and_eq_zero _ _).2 ((hpb_disj _ _ hA2 hB2).2 hd)
  have hqk := checkNo4Clique7_sound
    (hmem_m pq1 hpq1) (hmem_m pq2 hpq2) (hmem_m pq3 hpq3)
    (by rw [← hm0_eq]; exact hcompat pq0 hpq0 pq1 hpq1 h10.symm)
    (by rw [← hm0_eq]; exact hcompat pq0 hpq0 pq2 hpq2 h20.symm)
    (by rw [← hm0_eq]; exact hcompat pq0 hpq0 pq3 hpq3 h30.symm)
    (hcompat pq1 hpq1 pq2 hpq2 h21.symm)
    (hcompat pq1 hpq1 pq3 hpq3 h31.symm)
    (hcompat pq2 hpq2 pq3 hpq3 h32.symm)
  rw [← hm0_eq] at hqk
  have hsum_pb : ∀ pq ∈ S, (∑ i ∈ pb pq.2, f i) - (∑ i ∈ pb pq.1, f i) = d := fun pq hpq => by
    have h := hS pq hpq
    rw [hpb_sum _ (Finset.mem_powersetCard.1 h.2.1).1,
      hpb_sum _ (Finset.mem_powersetCard.1 h.1).1, h.2.2.2]
  have hcard_pb : ∀ pq ∈ S, #(pb pq.1) = #(pb pq.2) := fun pq hpq => by
    have h := hS pq hpq
    rw [hpb_card _ (Finset.mem_powersetCard.1 h.1).1, hpb_card _ (Finset.mem_powersetCard.1 h.2.1).1,
      (Finset.mem_powersetCard.1 h.1).2, (Finset.mem_powersetCard.1 h.2.1).2]
  simp only [quadrupleKills, Bool.or_eq_true] at hqk
  rcases hqk with (hk | hk) | hk
  · exact no_combo_kills_valid hv f hf_inj hf_mem
      (hsum_pb pq0 hpq0) (hsum_pb pq1 hpq1) (hsum_pb pq2 hpq2) (hsum_pb pq3 hpq3)
      (hcard_pb pq0 hpq0) (hcard_pb pq1 hpq1) (hcard_pb pq2 hpq2) (hcard_pb pq3 hpq3) hk
  · exact no_combo_kills_valid hv f hf_inj hf_mem
      (hsum_pb pq0 hpq0) (hsum_pb pq2 hpq2) (hsum_pb pq1 hpq1) (hsum_pb pq3 hpq3)
      (hcard_pb pq0 hpq0) (hcard_pb pq2 hpq2) (hcard_pb pq1 hpq1) (hcard_pb pq3 hpq3) hk
  · exact no_combo_kills_valid hv f hf_inj hf_mem
      (hsum_pb pq0 hpq0) (hsum_pb pq3 hpq3) (hsum_pb pq1 hpq1) (hsum_pb pq2 hpq2)
      (hcard_pb pq0 hpq0) (hcard_pb pq3 hpq3) (hcard_pb pq1 hpq1) (hcard_pb pq2 hpq2) hk

end PairClique7

section SumBounds

private lemma card_Q4_le_two {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) ≤ 2 := by
  classical
  set S := A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0
  rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h]; simp
  · have key : ∀ p ∈ S, 2 * (p.1 - p.2) ≠ 0 ∧ 2 * (2 * (p.1 - p.2)) = 0 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp1
      exact ⟨fun h => h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination h)), hp2⟩
    have img : S.image (fun p => p.1 - p.2) ⊆ {q.1 - q.2, -(q.1 - q.2)} := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨kp1, kp2⟩ := key p hp
      obtain ⟨kq1, kq2⟩ := key q hq
      have e2 : 2 * (p.1 - p.2) = 2 * (q.1 - q.2) := two_torsion_unique hN kp2 kq2 kp1 kq1
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hpq : p.1 - p.2 - (q.1 - q.2) = 0
      · left; linear_combination hpq
      · right
        have e3 := two_torsion_unique hN
          (show 2 * (p.1 - p.2 - (q.1 - q.2)) = 0 by linear_combination e2) kq2 hpq kq1
        linear_combination e3 + kq2
    have injS : Set.InjOn (fun p : ZMod N × ZMod N => p.1 - p.2) (S : Set (ZMod N × ZMod N)) := by
      intro p hp p' hp' h
      obtain ⟨a1, a2, ha12⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).1
      have := uniq_diff_of_inj hv hinj a1 a2 b1 b2 ha12 h
      exact Prod.ext this.1 this.2
    calc #S = #(S.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn injS).symm
      _ ≤ #({q.1 - q.2, -(q.1 - q.2)} : Finset (ZMod N)) := Finset.card_le_card img
      _ ≤ 2 := Finset.card_le_two

private lemma card_sum3_bound_even {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : ZMod N → Finset (ZMod N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image fun P => ∑ x ∈ P, x
  have hTcard : ∀ z ∈ A, #(T z) = #A := fun z _ =>
    Finset.card_image_of_injective A (add_right_injective (2 * z))
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  let L_ord := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card] at h1
    cases hn : #A with
    | zero => simp_all
    | succ k => rw [hn] at h1; simp [Nat.mul_succ] at h1 ⊢; omega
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
      have hne_b1a1 : b1 ≠ a1 := fun h => by
        subst h; exact hne (mul_two_eq_of_inj hinj hp1 hp2 (by linear_combination -hba1))
      have hdi := uniq_diff_of_inj hv hinj hb1 ha1 hb2 ha2 hne_b1a1 (by rw [hba1, hba2])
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
  have hdj : Disjoint R3 S3 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgT⟩
    rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨P, hP, hPsum⟩
    rw [Finset.mem_powersetCard] at hP
    let M : Multiset (ZMod N) := {z, z, y}
    have hmeq := multiset_eq_of_valid hv M
      (fun x hx => by simp [M] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      P hP.1 (by simp [M, hP.2]) (by simp [M]; linear_combination -hPsum)
    have h1 : 2 ≤ M.count z := by simp [M]
    have h2 : P.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 P.nodup z
    rw [hmeq] at h1; omega
  have hsub : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgT⟩
      rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
      exact Finset.mem_add.2 ⟨z + z, Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩, y, hy, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
      obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
      have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
      have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by
        rw [← hPeeq]; exact Finset.notMem_erase u P
      rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm]
      have hvA : v ∈ A := hP.1 (Finset.mem_erase.1 hvPe).2
      have hwA : w ∈ A := hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2
      exact Finset.mem_add.2 ⟨u + v, Finset.mem_add.2 ⟨u, hP.1 huP, v, hvA, rfl⟩, w, hwA, by ring⟩
  have hcard_le : #R3 + (#A).choose 3 ≤ #(A + A + A) := by
    rw [← card_powersetCard_sum hv 3, ← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self #A).two_dvd
  have hsq : #A * #A = #A + #A * (#A - 1) := by
    cases hn : #A with
    | zero => simp
    | succ k => simp [Nat.mul_succ]; ring
  change 2 * (#A * #A) ≤ 2 * #R3 + ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) at hbon
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #U_ord ≤ 2 * #(A + A + A)
  omega

private lemma card_inter_S_le_of_L_even {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤
      (#A - 2) + if (∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (z1 - z2) = c0 - a0 ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) then 1 else 0 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have hca_ne : c0 ≠ a0 := fun h => by
    subst h; exact hne (mul_two_eq_of_inj hinj hz1 hz2 (by linear_combination hca))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  have hSh_le : #Sh ≤ #A - 2 := by
    calc #Sh ≤ #(A.erase c0 |>.erase a0) := Finset.card_image_le
      _ = #A - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hca_ne.symm, ha0⟩),
          Finset.card_erase_of_mem hc0]; omega
  let Rem := (S_z1 ∩ S_z2) \ Sh
  have hmem_rem : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A,
      2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0 ∧ g = 2 * z1 + c0 + b := by
    intro g hg
    have hgI := (Finset.mem_sdiff.1 hg).1
    have hgN := (Finset.mem_sdiff.1 hg).2
    rcases Finset.mem_inter.1 hgI with ⟨hg1, hg2⟩
    rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
    have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = c0 - a0 := by linear_combination hQeq + hca
    have hPc := (Finset.mem_powersetCard.1 hP).2
    have hQc := (Finset.mem_powersetCard.1 hQ).2
    have hPsub := (Finset.mem_powersetCard.1 hP).1
    have hQsub := (Finset.mem_powersetCard.1 hQ).1
    have hdj : Disjoint P Q := by
      by_contra hnd
      rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
      obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two hPc hxP
      obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc hxQ
      rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
      have haA : a ∈ A := hPsub (by rw [hPeq]; simp)
      have hcA : c ∈ A := hQsub (by rw [hQeq']; simp)
      rcases uniq_diff_of_inj hv hinj hc0 ha0 hcA haA hca_ne (by linear_combination -hdiff) with ⟨rfl, rfl⟩
      apply hgN
      refine Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hax.symm, Finset.mem_erase.2 ⟨hcx.symm, hPsub hxP⟩⟩, ?_⟩
      rw [hPeq, Finset.sum_pair hax.symm]; ring
    have ha0Q : a0 ∈ Q := by
      by_contra ha0_not
      let Q' := insert a0 Q
      have hmeq := multiset_eq_of_valid hv (c0 ::ₘ P.val)
        (fun x hx => by rw [Multiset.mem_cons] at hx; rcases hx with rfl | hx; exact hc0; exact hPsub hx)
        Q' (Finset.insert_subset ha0 hQsub)
        (by rw [Multiset.card_cons, Finset.card_val, hPc, Finset.card_insert_of_notMem ha0_not, hQc])
        (by rw [Multiset.sum_cons, Finset.sum_insert ha0_not]
            have h1 : P.val.sum = ∑ x ∈ P, x := Finset.sum_val P
            rw [h1]; linear_combination -hdiff)
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      obtain ⟨v, hvu, hPeq⟩ := pair_eq_of_mem_of_card_two hPc huP
      have huQ' : u ∈ Q' := by
        have : u ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huP
        exact this
      have hvQ' : v ∈ Q' := by
        have : v ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hPeq]; simp)
        exact this
      have hu_eq : u = a0 := (Finset.mem_insert.1 huQ').resolve_right (Finset.disjoint_left.1 hdj huP)
      have hv_eq : v = a0 := (Finset.mem_insert.1 hvQ').resolve_right (Finset.disjoint_left.1 hdj (by rw [hPeq]; simp))
      exact hvu (by rw [hu_eq, hv_eq])
    have hc0P : c0 ∈ P := by
      by_contra hc0_not
      let P' := insert c0 P
      have hmeq := multiset_eq_of_valid hv (a0 ::ₘ Q.val)
        (fun x hx => by rw [Multiset.mem_cons] at hx; rcases hx with rfl | hx; exact ha0; exact hQsub hx)
        P' (Finset.insert_subset hc0 hPsub)
        (by rw [Multiset.card_cons, Finset.card_val, hQc, Finset.card_insert_of_notMem hc0_not, hPc])
        (by rw [Multiset.sum_cons, Finset.sum_insert hc0_not]
            have h1 : Q.val.sum = ∑ x ∈ Q, x := Finset.sum_val Q
            rw [h1]; linear_combination hdiff)
      obtain ⟨u, huQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      obtain ⟨v, hvu, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc huQ
      have huP' : u ∈ P' := by
        have : u ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huQ
        exact this
      have hvP' : v ∈ P' := by
        have : v ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hQeq']; simp)
        exact this
      have hu_eq : u = c0 := (Finset.mem_insert.1 huP').resolve_right (Finset.disjoint_right.1 hdj huQ)
      have hv_eq : v = c0 := (Finset.mem_insert.1 hvP').resolve_right (Finset.disjoint_right.1 hdj (by rw [hQeq']; simp))
      exact hvu (by rw [hu_eq, hv_eq])
    obtain ⟨b, hbc0, hPeq⟩ := pair_eq_of_mem_of_card_two hPc hc0P
    obtain ⟨d, hda0, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc ha0Q
    rw [hPeq, hQeq', Finset.sum_pair hbc0.symm, Finset.sum_pair hda0.symm] at hdiff
    refine ⟨d, hQsub (by rw [hQeq']; simp), b, hPsub (by rw [hPeq]; simp),
      by linear_combination -hdiff, hbc0, hda0, ?_⟩
    rw [hPeq, Finset.sum_pair hbc0.symm]; ring
  have hRem_le : #Rem ≤ if (∃ c0' ∈ A, ∃ a0' ∈ A, 2 * (z1 - z2) = c0' - a0' ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0' - a0') = d - b ∧ b ≠ c0' ∧ d ≠ a0') then 1 else 0 := by
    split_ifs with hex
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases hmem_rem g1 hg1 with ⟨d1, hd1, b1, hb1, heq1, _, _, rfl⟩
      rcases hmem_rem g2 hg2 with ⟨d2, hd2, b2, hb2, heq2, _, _, rfl⟩
      have hd1b1 : d1 ≠ b1 := fun h => by
        subst h; exact hca_ne (mul_two_eq_of_inj hinj hc0 ha0 (by linear_combination heq1))
      have hdi := uniq_diff_of_inj hv hinj hd1 hb1 hd2 hb2 hd1b1 (by rw [← heq1, ← heq2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases hmem_rem g hg with ⟨d, hd, b, hb, heq, hbc0, hda0, _⟩
      exact hex ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, heq, hbc0, hda0⟩
  have hcu : #(S_z1 ∩ S_z2) ≤ #Sh + #Rem := by
    have hsub : S_z1 ∩ S_z2 ⊆ Sh ∪ Rem := fun x hx => by
      by_cases hxSh : x ∈ Sh
      · exact Finset.mem_union_left _ hxSh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxSh⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact le_trans hcu (Nat.add_le_add hSh_le hRem_le)

private lemma card_inter_S_le_of_U_card7 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 7)
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤
      3 + if 2 * (2 * (z1 - z2)) = 0 then 3 else 0 := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  let d := 2 * (z1 - z2)
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Pairs := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 ∧ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d
  have hPairs_spec : ∀ pq ∈ Pairs, pq.1 ∈ A.powersetCard 2 ∧ pq.2 ∈ A.powersetCard 2 ∧
      Disjoint pq.1 pq.2 ∧ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d := by
    intro pq hpq
    have h := Finset.mem_filter.1 hpq
    have hp := Finset.mem_product.1 h.1
    exact ⟨hp.1, hp.2, h.2.1, h.2.2⟩
  have hsub : S_z1 ∩ S_z2 ⊆ Pairs.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
    rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
    have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = d := by linear_combination hQeq
    have hdj : Disjoint P Q := by
      by_contra hnd
      rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
      obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
      obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
      rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
      exact hU ⟨c, (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq']; simp),
        a, (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp), by linear_combination -hdiff⟩
    exact Finset.mem_image.2 ⟨(P, Q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, hdj, hdiff⟩, rfl⟩
  have hleP : #(S_z1 ∩ S_z2) ≤ #Pairs := (Finset.card_le_card hsub).trans Finset.card_image_le
  split_ifs with h4
  · -- Order-4 case: split Pairs by min-val comparison into two reverse-free halves
    let minVal : Finset (ZMod N) → ℕ := fun P =>
      if h : (P.image ZMod.val).Nonempty then (P.image ZMod.val).min' h else 0
    let S1 := Pairs.filter fun pq => minVal pq.1 < minVal pq.2
    let S2 := Pairs.filter fun pq => minVal pq.2 < minVal pq.1
    have hne_min : ∀ pq ∈ Pairs, minVal pq.1 ≠ minVal pq.2 := by
      intro pq hpq heq
      have h := hPairs_spec pq hpq
      have hPne : (pq.1.image ZMod.val).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h.1).2]; omega)
        exact ⟨x.val, Finset.mem_image_of_mem _ hx⟩
      have hQne : (pq.2.image ZMod.val).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h.2.1).2]; omega)
        exact ⟨x.val, Finset.mem_image_of_mem _ hx⟩
      have hm1 := Finset.min'_mem _ hPne
      have hm2 := Finset.min'_mem _ hQne
      simp only [minVal, dif_pos hPne, dif_pos hQne] at heq
      rcases Finset.mem_image.1 hm1 with ⟨x, hx1, hx1v⟩
      rcases Finset.mem_image.1 hm2 with ⟨y, hy2, hy2v⟩
      have hxy : x = y := ZMod.val_injective N (by rw [hx1v, hy2v, heq])
      exact Finset.disjoint_left.1 h.2.2.1 hx1 (hxy ▸ hy2)
    have hcov : Pairs ⊆ S1 ∪ S2 := by
      intro pq hpq
      rcases lt_or_gt_of_ne (hne_min pq hpq) with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpq, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpq, hgt⟩)
    have hS1_le : #S1 ≤ 3 :=
      card_pairs_le_three_card7 hv hinj hA S1
        (fun pq hpq => hPairs_spec pq (Finset.mem_filter.1 hpq).1)
        (fun pq1 h1 pq2 h2 ⟨he1, he2⟩ => by
          have m1 := (Finset.mem_filter.1 h1).2
          have m2 := (Finset.mem_filter.1 h2).2
          rw [he1, he2] at m1; omega)
    have hS2_le : #S2 ≤ 3 :=
      card_pairs_le_three_card7 hv hinj hA S2
        (fun pq hpq => hPairs_spec pq (Finset.mem_filter.1 hpq).1)
        (fun pq1 h1 pq2 h2 ⟨he1, he2⟩ => by
          have m1 := (Finset.mem_filter.1 h1).2
          have m2 := (Finset.mem_filter.1 h2).2
          rw [he1, he2] at m1; omega)
    have hP6 : #Pairs ≤ 6 := by
      calc #Pairs ≤ #(S1 ∪ S2) := Finset.card_le_card hcov
        _ ≤ #S1 + #S2 := Finset.card_union_le _ _
        _ ≤ 6 := by omega
    change #(S_z1 ∩ S_z2) ≤ 3 + 3; omega
  · have hP3 : #Pairs ≤ 3 :=
      card_pairs_le_three_card7 hv hinj hA Pairs hPairs_spec fun pq1 h1 pq2 h2 ⟨he1, he2⟩ => by
        have hs1 := (hPairs_spec pq1 h1).2.2.2
        have hs2 := (hPairs_spec pq2 h2).2.2.2
        rw [he1, he2] at hs1
        exact h4 (by linear_combination -(hs1 + hs2))
    change #(S_z1 ∩ S_z2) ≤ 3 + 0; omega

private lemma card_sum4_bound_card7 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 7) :
    546 + 3 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤
      6 * #(A + A + A + A) + 3 * #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) := by
  classical
  let S : ZMod N → Finset (ZMod N) := fun z => (A.powersetCard 2).image fun P => 2 * z + ∑ x ∈ P, x
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image fun P => ∑ x ∈ P, x
  have hScard : ∀ z ∈ A, #(S z) = 21 := fun z _ => by
    rw [Finset.card_image_of_injOn (fun P hP Q hQ heq =>
      subset_sum_inj hv 2 hP hQ (by linear_combination heq)), Finset.card_powersetCard, hA]
    decide
  have hS1 : ∑ z ∈ A, #(S z) = 147 := by
    rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul, hA]
  let P_L : ZMod N × ZMod N → Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let P_Good : ZMod N × ZMod N → Prop := fun p =>
    ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let P_Q4 : ZMod N × ZMod N → Prop := fun p => 2 * (2 * (p.1 - p.2)) = 0
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter fun p => ¬ P_L p
  let Dead_ord := A.offDiag.filter fun p => P_L p ∧ ¬ P_Good p
  let Alive_ord := A.offDiag.filter fun p => P_L p ∧ P_Good p
  let Q4 := A.offDiag.filter P_Q4
  have hLU : #L_ord + #U_ord = 42 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, hA] at h1; omega
  have hLD : #Alive_ord + #Dead_ord = #L_ord := by
    have h1 := Finset.card_filter_add_card_filter_not (s := L_ord) P_Good
    have e1 : L_ord.filter P_Good = Alive_ord := by ext p; simp [L_ord, Alive_ord, and_assoc]
    have e2 : L_ord.filter (fun p => ¬ P_Good p) = Dead_ord := by ext p; simp [L_ord, Dead_ord, and_assoc]
    rw [e1, e2] at h1; exact h1
  have hQ4_U : Q4 ⊆ U_ord := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, h4⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
    refine Finset.mem_filter.2 ⟨hpO, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have hne : u ≠ v := fun h => by
      subst h; exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
    have h2uv : 2 * u = 2 * v := by linear_combination h4 - 2 * huv
    exact hne (mul_two_eq_of_inj hinj hu hv' h2uv)
  have hpt : ∀ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
      (if P_L p then 5 else 0) + (if P_L p ∧ P_Good p then 1 else 0) +
      (if ¬ P_L p then 3 else 0) + (if P_Q4 p then 3 else 0) := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
    by_cases hL : P_L p
    · have hnotQ4 : ¬ P_Q4 p := fun hq =>
        (Finset.mem_filter.1 (hQ4_U (Finset.mem_filter.2 ⟨hp, hq⟩))).2 hL
      have h : #(S p.1 ∩ S p.2) ≤ 5 + if P_Good p then 1 else 0 := by
        simpa [S, P_Good, hA] using card_inter_S_le_of_L_even hv hinj hp1 hp2 hne hL
      by_cases hG : P_Good p
      · simp only [hL, hG, hnotQ4, and_self, not_true_eq_false, ↓reduceIte, add_zero] at h ⊢; exact h
      · simp only [hL, hG, hnotQ4, and_false, not_true_eq_false, ↓reduceIte, add_zero] at h ⊢; exact h
    · have h : #(S p.1 ∩ S p.2) ≤ 3 + if P_Q4 p then 3 else 0 :=
        card_inter_S_le_of_U_card7 hN hv hinj hA hp1 hp2 hne hL
      by_cases hq : P_Q4 p
      · simp only [hL, hq, false_and, not_false_eq_true, ↓reduceIte, zero_add] at h ⊢; exact h
      · simp only [hL, hq, false_and, not_false_eq_true, ↓reduceIte, zero_add, add_zero] at h ⊢; exact h
  have hS2_le : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤ 5 * #L_ord + #Alive_ord + 3 * #U_ord + 3 * #Q4 := by
    calc ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2)
        ≤ ∑ p ∈ A.offDiag, ((if P_L p then 5 else 0) + (if P_L p ∧ P_Good p then 1 else 0) +
            (if ¬ P_L p then 3 else 0) + (if P_Q4 p then 3 else 0)) := Finset.sum_le_sum hpt
      _ = 5 * #L_ord + #Alive_ord + 3 * #U_ord + 3 * #Q4 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
          simp [L_ord, Alive_ord, U_ord, Q4, smul_eq_mul, mul_comm]
  have hbon := bonferroni_k4 A S
  rw [hS1] at hbon
  have hdj : Disjoint R4 S4 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgS⟩
    rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQsum⟩
    rw [Finset.mem_powersetCard] at hP hQ
    let M : Multiset (ZMod N) := z ::ₘ z ::ₘ P.val
    have hmeq := multiset_eq_of_valid hv M
      (fun x hx => by simp [M] at hx; rcases hx with rfl | hx; exact hz; exact hP.1 hx)
      Q hQ.1 (by simp [M, hP.2, hQ.2]) (by simp [M]; linear_combination -hQsum)
    have h1 : 2 ≤ M.count z := by simp [M]
    have h2 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
    rw [hmeq] at h1; omega
  have hsub : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgS⟩
      rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨a, haP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      obtain ⟨b, hba, hPeq⟩ := pair_eq_of_mem_of_card_two hP.2 haP
      rw [hPeq, Finset.sum_pair hba.symm]
      have hzz : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      have hzza : (z + z) + a ∈ A + A + A :=
        Finset.mem_add.2 ⟨z + z, hzz, a, hP.1 (by rw [hPeq]; simp), rfl⟩
      exact Finset.mem_add.2 ⟨(z + z) + a, hzza, b, hP.1 (by rw [hPeq]; simp), by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨Q, hQ, rfl⟩
      rw [Finset.mem_powersetCard] at hQ
      obtain ⟨a, haQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      have hc1 : #(Q.erase a) = 3 := by rw [Finset.card_erase_of_mem haQ, hQ.2]
      obtain ⟨b, hbQ1⟩ := Finset.card_pos.1 (by omega : 0 < #(Q.erase a))
      have hc2 : #((Q.erase a).erase b) = 2 := by rw [Finset.card_erase_of_mem hbQ1, hc1]
      obtain ⟨c, hcQ2⟩ := Finset.card_pos.1 (by omega : 0 < #((Q.erase a).erase b))
      obtain ⟨d, hdc, hQ2eq⟩ := pair_eq_of_mem_of_card_two hc2 hcQ2
      have hQ1eq : Q.erase a = insert b {c, d} := by rw [← hQ2eq, Finset.insert_erase hbQ1]
      have hQeq : Q = insert a (insert b {c, d}) := by rw [← hQ1eq, Finset.insert_erase haQ]
      have hb_not : b ∉ ({c, d} : Finset (ZMod N)) := by
        rw [← hQ2eq]; exact Finset.notMem_erase b (Q.erase a)
      have ha_not : a ∉ insert b ({c, d} : Finset (ZMod N)) := by
        rw [← hQ1eq]; exact Finset.notMem_erase a Q
      rw [hQeq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_pair hdc.symm]
      have haA : a ∈ A := hQ.1 haQ
      have hbA : b ∈ A := hQ.1 (Finset.mem_erase.1 hbQ1).2
      have hcA : c ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hcQ2).2).2
      have hdA : d ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (by rw [hQ2eq]; simp)).2).2
      exact Finset.mem_add.2 ⟨(a + b) + c,
        Finset.mem_add.2 ⟨a + b, Finset.mem_add.2 ⟨a, haA, b, hbA, rfl⟩, c, hcA, rfl⟩,
        d, hdA, by ring⟩
  have hS4card : #S4 = 35 := by rw [card_powersetCard_sum hv 4, hA]; decide
  have h4A : #R4 + 35 ≤ #(A + A + A + A) := by
    rw [← hS4card, ← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 4 * 147 ≤ 6 * #R4 + ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) at hbon
  change 546 + 3 * #U_ord + #Dead_ord ≤ 6 * #(A + A + A + A) + 3 * #Q4
  omega

private lemma master_ineq_card7 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 7) :
    714 + 6 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      6 * N + 3 * #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) := by
  have hs3 := card_sum3_bound_even hv hinj
  have hs4 := card_sum4_bound_card7 hN hv hinj hA
  have h3repr : ∀ g ∈ A + A + A, ∃ M : Multiset (ZMod N), M.card = 3 ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum = g := by
    intro g hg
    rcases Finset.mem_add.1 hg with ⟨ab, hab, c, hc, rfl⟩
    rcases Finset.mem_add.1 hab with ⟨a, ha, b, hb, rfl⟩
    exact ⟨{a, b, c}, by simp, fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption,
      by simp [add_assoc]⟩
  have h4repr : ∀ g ∈ A + A + A + A, ∃ M : Multiset (ZMod N), M.card = 4 ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum = g := by
    intro g hg
    rcases Finset.mem_add.1 hg with ⟨abc, habc, d, hd, rfl⟩
    obtain ⟨M, hMc, hMA, hMs⟩ := h3repr abc habc
    exact ⟨d ::ₘ M, by simp [hMc], fun x hx => by rw [Multiset.mem_cons] at hx; rcases hx with rfl | hx; exact hd; exact hMA x hx,
      by simp [hMs, add_comm]⟩
  have hdual := duality_sum hN hv (by omega : 4 + 3 = #A) h4repr h3repr
  have h72 : Nat.choose 7 2 = 21 := by decide
  have h73 : Nat.choose 7 3 = 35 := by decide
  have h74 : Nat.choose 7 4 = 35 := by decide
  rw [hA, h72, h73] at hs3
  rw [hA, h74] at hdual
  omega

end SumBounds

section ParityAndEndgame

private lemma val_sub_mod_two {N : ℕ} (hN : 0 < N) (hev : N % 2 = 0) (u v : ZMod N) :
    (u - v).val % 2 = (u.val + v.val) % 2 := by
  haveI : NeZero N := ⟨by omega⟩
  have h1 : (u - v).val + v.val ≡ u.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
  have h2 : (u - v).val + v.val ≡ u.val [MOD 2] := h1.of_dvd (Nat.dvd_of_mod_eq_zero hev)
  change ((u - v).val + v.val) % 2 = u.val % 2 at h2
  omega

private lemma val_two_mul_mod_two {N : ℕ} (hN : 0 < N) (hev : N % 2 = 0) (x : ZMod N) :
    (2 * x).val % 2 = 0 := by
  haveI : NeZero N := ⟨by omega⟩
  have h1 : (2 * x).val = (2 * x.val) % N := by
    rw [← ZMod.val_natCast]; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1]
  have hdvd : 2 ∣ N := Nat.dvd_of_mod_eq_zero hev
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private lemma card_L_le_two_mul_same_parity {N : ℕ} (hN : 0 < N) (hev : N % 2 = 0)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #(A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * (#(A.filter fun a => a.val % 2 = 0) * (#(A.filter fun a => a.val % 2 = 0) - 1) +
           #(A.filter fun a => a.val % 2 = 1) * (#(A.filter fun a => a.val % 2 = 1) - 1)) := by
  classical
  set E := A.filter fun a => a.val % 2 = 0
  set O := A.filter fun a => a.val % 2 = 1
  let L := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let D_same := (E.offDiag ∪ O.offDiag).image fun p => p.1 - p.2
  have hmaps : ∀ p ∈ L, 2 * (p.1 - p.2) ∈ D_same := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, u, hu, v, hv', huv⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨hp1, hp2, hne⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj hp1 hp2 (by linear_combination huv))
    have hev_uv : (u - v).val % 2 = 0 := by rw [← huv]; exact val_two_mul_mod_two hN hev _
    have hpar : (u.val + v.val) % 2 = 0 := by rwa [val_sub_mod_two hN hev] at hev_uv
    refine Finset.mem_image.2 ⟨(u, v), ?_, huv.symm⟩
    by_cases hu0 : u.val % 2 = 0
    · have hv0 : v.val % 2 = 0 := by omega
      exact Finset.mem_union_left _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, hu0⟩, Finset.mem_filter.2 ⟨hv', hv0⟩, huv_ne⟩)
    · have hu1 : u.val % 2 = 1 := by omega
      have hv1 : v.val % 2 = 1 := by omega
      exact Finset.mem_union_right _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, hu1⟩, Finset.mem_filter.2 ⟨hv', hv1⟩, huv_ne⟩)
  have hfib : ∀ d ∈ D_same, #(L.filter fun p => 2 * (p.1 - p.2) = d) ≤ 2 := by
    intro d _
    set F := L.filter fun p => 2 * (p.1 - p.2) = d
    rcases F.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]; simp
    · have hqO := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).1
      have hqd : 2 * (q.1 - q.2) = d := (Finset.mem_filter.1 hq).2
      have hsub : F.image (fun p => p.1 - p.2) ⊆
          {q.1 - q.2, (q.1 - q.2) + ((N / 2 : ℕ) : ZMod N)} := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
        have hpd : 2 * (p.1 - p.2) = d := (Finset.mem_filter.1 hp).2
        have h2 : 2 * ((p.1 - p.2) - (q.1 - q.2)) = 0 := by linear_combination hpd - hqd
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : (p.1 - p.2) - (q.1 - q.2) = 0
        · left; linear_combination h0
        · right
          have hM0 : ((N / 2 : ℕ) : ZMod N) ≠ 0 := by
            haveI : NeZero N := ⟨by omega⟩
            intro h; have := congrArg ZMod.val h
            rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at this; omega
          have h2M : 2 * ((N / 2 : ℕ) : ZMod N) = 0 := by
            have : (2 * (N / 2) : ℕ) = N := by omega
            have hcast := congrArg (Nat.cast (R := ZMod N)) this
            push_cast at hcast; rw [ZMod.natCast_self] at hcast; exact hcast
          have heq := two_torsion_unique hN h2 h2M h0 hM0
          linear_combination heq
      have hinjF : Set.InjOn (fun p : ZMod N × ZMod N => p.1 - p.2) (F : Set (ZMod N × ZMod N)) := by
        intro p hp p' hp' h
        obtain ⟨a1, a2, ha12⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1).1
        obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).1).1
        have := uniq_diff_of_inj hv hinj a1 a2 b1 b2 ha12 h
        exact Prod.ext this.1 this.2
      calc #F = #(F.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn hinjF).symm
        _ ≤ #({q.1 - q.2, (q.1 - q.2) + ((N / 2 : ℕ) : ZMod N)} : Finset (ZMod N)) :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  have hL_le : #L ≤ 2 * #D_same := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod N × ZMod N => 2 * (p.1 - p.2)) hmaps
    rw [hpart]
    calc ∑ d ∈ D_same, #(L.filter fun p => 2 * (p.1 - p.2) = d)
        ≤ ∑ _d ∈ D_same, 2 := Finset.sum_le_sum hfib
      _ = 2 * #D_same := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD_le : #D_same ≤ #E * (#E - 1) + #O * (#O - 1) := by
    calc #D_same ≤ #(E.offDiag ∪ O.offDiag) := Finset.card_image_le
      _ ≤ #E.offDiag + #O.offDiag := Finset.card_union_le _ _
      _ = #E * (#E - 1) + #O * (#O - 1) := by
          rw [Finset.offDiag_card, Finset.offDiag_card]
          have h1 : ∀ k : ℕ, k * k - k = k * (k - 1) := fun k => by
            cases k with | zero => simp | succ m => simp [Nat.mul_succ]
          rw [h1 #E, h1 #O]
  change #L ≤ 2 * (#E * (#E - 1) + #O * (#O - 1))
  omega

-- Endgame for N = 122 (M = 61)

private def S_unit61 : Finset (ZMod 61) :=
  ((Finset.range 11).image fun k => (2 : ZMod 61) ^ k) ∪
  ((Finset.range 11).image fun k => -((2 : ZMod 61) ^ k))

private def S_unit61_list : List Nat :=
  [1, 2, 3, 4, 6, 8, 12, 13, 16, 24, 29, 32, 37, 45, 48, 49, 53, 55, 57, 58, 59, 60]

private def inS61 (x : Nat) : Bool :=
  S_unit61_list.contains (x % 61)

private def listAllDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listAllDistinct xs

private def sidonLoop4 (x y z : Nat) : List Nat → Bool
  | [] => true
  | w :: r4 =>
    if inS61 (w + 61 - x) && inS61 (w + 61 - y) && inS61 (w + 61 - z) then
      let pts := [0, x, y, z, w]
      let diffs := pts.flatMap fun u =>
        pts.filterMap fun v => if u == v then none else some ((u + 61 - v) % 61)
      !(listAllDistinct diffs) && sidonLoop4 x y z r4
    else sidonLoop4 x y z r4

private def sidonLoop3 (x y : Nat) : List Nat → Bool
  | [] => true
  | z :: r3 =>
    if inS61 (z + 61 - x) && inS61 (z + 61 - y) then
      sidonLoop4 x y z r3 && sidonLoop3 x y r3
    else sidonLoop3 x y r3

private def sidonLoop2 (x : Nat) : List Nat → Bool
  | [] => true
  | y :: r2 =>
    if inS61 (y + 61 - x) then
      sidonLoop3 x y r2 && sidonLoop2 x r2
    else sidonLoop2 x r2

private def sidonLoop1 : List Nat → Bool
  | [] => true
  | x :: r1 => sidonLoop2 x r1 && sidonLoop1 r1

private def noSidon5InS61 : Bool :=
  sidonLoop1 S_unit61_list

private theorem noSidon5InS61_true : noSidon5InS61 = true := by
  decide +kernel

private theorem inS61_iff (x : ZMod 61) : inS61 x.val = true ↔ x ∈ S_unit61 := by
  revert x; decide +kernel

private lemma arc_of_period30 (c : ZMod 30 → Bool)
    (hcnt : #(Finset.univ.filter fun k : ZMod 30 => c k = true) = 11)
    (htr : #(Finset.univ.filter fun k : ZMod 30 => c k = true ∧ c (k + 1) = false) ≤ 1) :
    ∃ s : ZMod 30, ∀ k : ZMod 30, c k = true ↔ (k - s).val < 11 := by
  classical
  have hex : ∃ r : ZMod 30, c r = true ∧ c (r + 1) = false := by
    by_contra hall
    push Not at hall
    have hstep : ∀ k : ZMod 30, c k = true → c (k + 1) = true := fun k hk => by
      have := hall k hk; cases hc : c (k + 1) <;> simp_all
    obtain ⟨k0, hk0⟩ := Finset.card_pos.1 (by omega : 0 < #(Finset.univ.filter fun k : ZMod 30 => c k = true))
    have hk0' : c k0 = true := (Finset.mem_filter.1 hk0).2
    have hall_t : ∀ m : ℕ, c (k0 + (m : ZMod 30)) = true := by
      intro m; induction m with
      | zero => simpa using hk0'
      | succ m ih =>
        have : k0 + ((m + 1 : ℕ) : ZMod 30) = (k0 + (m : ZMod 30)) + 1 := by push_cast; ring
        rw [this]; exact hstep _ ih
    have hall_true : ∀ k : ZMod 30, c k = true := fun k => by
      have := hall_t (k - k0).val
      have heq : k0 + ((k - k0).val : ZMod 30) = k := by rw [ZMod.natCast_zmod_val]; ring
      rwa [heq] at this
    have : #(Finset.univ.filter fun k : ZMod 30 => c k = true) = 30 := by
      rw [Finset.filter_true_of_mem fun k _ => hall_true k, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨r, hrt, hrf⟩ := hex
  have huniq : ∀ k : ZMod 30, c k = true → c (k + 1) = false → k = r := by
    intro k hkt hkf
    by_contra hne
    have hsub : ({k, r} : Finset (ZMod 30)) ⊆ Finset.univ.filter fun j : ZMod 30 => c j = true ∧ c (j + 1) = false := by
      intro j hj; simp at hj; rcases hj with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hkt, hkf⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrt, hrf⟩
    have := (Finset.card_le_card hsub).trans htr
    rw [Finset.card_pair hne] at this; omega
  let d : ℕ → Bool := fun m => c (r + 1 + (m : ZMod 30))
  have hd_mono : ∀ m < 29, d m = true → d (m + 1) = true := by
    intro m hm hdm
    by_contra hfalse
    have hf : d (m + 1) = false := by cases h : d (m + 1) <;> simp_all
    have heq : r + 1 + ((m + 1 : ℕ) : ZMod 30) = (r + 1 + (m : ZMod 30)) + 1 := by push_cast; ring
    have hf' : c ((r + 1 + (m : ZMod 30)) + 1) = false := by
      dsimp only [d] at hf; rwa [heq] at hf
    have hkr := huniq (r + 1 + (m : ZMod 30)) hdm hf'
    have h1 : ((m + 1 : ℕ) : ZMod 30) = 0 := by push_cast; linear_combination hkr
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at h2
    omega
  have hd_mono_le : ∀ a b, a ≤ b → b < 30 → d a = true → d b = true := by
    intro a b hab hb hda
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact hda
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hda
      · exact hd_mono b (by omega) (ih (by omega) (by omega))
  have hcnt_d : #((Finset.range 30).filter fun m => d m = true) = 11 := by
    have hbij : (Finset.univ.filter fun k : ZMod 30 => c k = true) =
        ((Finset.range 30).filter fun m => d m = true).image (fun m : ℕ => r + 1 + (m : ZMod 30)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, d]
      constructor
      · intro hk
        refine ⟨(k - (r + 1)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
        · rw [ZMod.natCast_zmod_val, show r + 1 + (k - (r + 1)) = k by ring]; exact hk
        · rw [ZMod.natCast_zmod_val]; ring
      · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm
    rw [hbij, Finset.card_image_of_injOn] at hcnt
    · exact hcnt
    · intro a ha b hb hab
      have ha' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      have hb' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
      have h1 : (a : ZMod 30) = (b : ZMod 30) := by linear_combination hab
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] at h2
  have hd19 : d 19 = true := by
    by_contra h19
    have hf19 : d 19 = false := by cases h : d 19 <;> simp_all
    have hsub : ((Finset.range 30).filter fun m => d m = true) ⊆ Finset.Ico 20 30 := by
      intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hm30, hdm⟩
      rw [Finset.mem_range] at hm30
      rw [Finset.mem_Ico]
      refine ⟨?_, hm30⟩
      by_contra hle
      have := hd_mono_le m 19 (by omega) (by omega) hdm
      rw [hf19] at this; exact Bool.false_ne_true this
    have := Finset.card_le_card hsub
    rw [hcnt_d, Nat.card_Ico] at this; omega
  have hd18 : d 18 = false := by
    by_contra h18
    have ht18 : d 18 = true := by cases h : d 18 <;> simp_all
    have hsub : Finset.Ico 18 30 ⊆ (Finset.range 30).filter fun m => d m = true := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hm.2, hd_mono_le 18 m hm.1 hm.2 ht18⟩
    have := Finset.card_le_card hsub
    rw [hcnt_d, Nat.card_Ico] at this; omega
  have hd_iff : ∀ m < 30, d m = true ↔ 19 ≤ m := by
    intro m hm
    constructor
    · intro hdm
      by_contra hlt
      have := hd_mono_le m 18 (by omega) (by omega) hdm
      rw [hd18] at this; exact Bool.false_ne_true this
    · intro hge; exact hd_mono_le 19 m hge hm hd19
  refine ⟨r + 20, fun k => ?_⟩
  let m := (k - (r + 1)).val
  have hm : m < 30 := ZMod.val_lt _
  have hk_eq : r + 1 + (m : ZMod 30) = k := by
    dsimp only [m]; rw [ZMod.natCast_zmod_val]; ring
  have hck : c k = d m := by simp [d, hk_eq]
  rw [hck, hd_iff m hm]
  have hshift : (k - (r + 20)).val = (m + 11) % 30 := by
    have h1 : k - (r + 20) = ((m + 11 : ℕ) : ZMod 30) := by
      push_cast; rw [← hk_eq]
      have h30 : (30 : ZMod 30) = 0 := rfl
      linear_combination -h30
    rw [h1, ZMod.val_natCast]
  rw [hshift]; omega

private lemma S_eq_mul_S_unit61 (S : Finset (ZMod 61)) (h0 : (0 : ZMod 61) ∉ S)
    (hcard : #S = 22) (hneg : ∀ s ∈ S, -s ∈ S)
    (hexit : #(S.filter fun s => 2 * s ∉ S) ≤ 2) :
    ∃ c : ZMod 61, c ≠ 0 ∧ S = S_unit61.image (c * ·) := by
  classical
  have hpow_bij : Function.Bijective (fun k : Fin 60 => (⟨(2 : ZMod 61) ^ k.val,
      by revert k; decide +kernel⟩ : {x : ZMod 61 // x ≠ 0})) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by decide⟩
    decide +kernel
  have hpow30 : (2 : ZMod 61) ^ 30 = -1 := by decide
  have hpow60 : (2 : ZMod 61) ^ 60 = 1 := by decide
  let b : Fin 60 → Bool := fun k => decide ((2 : ZMod 61) ^ k.val ∈ S)
  let c : ZMod 30 → Bool := fun k => b ⟨k.val, by have := ZMod.val_lt k; omega⟩
  have hpow_add30 : ∀ k : ZMod 30, (2 : ZMod 61) ^ (k.val + 30) = -((2 : ZMod 61) ^ k.val) := by
    intro k; rw [pow_add, hpow30]; ring
  have hper : ∀ k : ZMod 30, b ⟨k.val + 30, by have := ZMod.val_lt k; omega⟩ = c k := by
    intro k
    simp only [b, c, hpow_add30]
    by_cases h : (2 : ZMod 61) ^ k.val ∈ S
    · simp [h, hneg _ h]
    · have h' : -((2 : ZMod 61) ^ k.val) ∉ S := fun hm => h (by simpa using hneg _ hm)
      simp [h, h']
  have hpow_inj : Function.Injective (fun k : Fin 60 => (2 : ZMod 61) ^ k.val) := fun i j hij =>
    hpow_bij.1 (Subtype.ext hij)
  have hpow_surj : ∀ x : ZMod 61, x ≠ 0 → ∃ k : Fin 60, (2 : ZMod 61) ^ k.val = x := fun x hx => by
    obtain ⟨k, hk⟩ := hpow_bij.2 ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hb_cnt : #(Finset.univ.filter fun k : Fin 60 => b k = true) = 22 := by
    have himg : (Finset.univ.filter fun k : Fin 60 => b k = true).image (fun k => (2 : ZMod 61) ^ k.val) = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, b, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        obtain ⟨k, rfl⟩ := hpow_surj x hx0
        exact ⟨k, hx, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hpow_inj] at hcard
    exact hcard
  have hc_cnt : #(Finset.univ.filter fun k : ZMod 30 => c k = true) = 11 := by
    let f1 : ZMod 30 → Fin 60 := fun k => ⟨k.val, by have := ZMod.val_lt k; omega⟩
    let f2 : ZMod 30 → Fin 60 := fun k => ⟨k.val + 30, by have := ZMod.val_lt k; omega⟩
    let T := Finset.univ.filter fun k : ZMod 30 => c k = true
    have hsplit : (Finset.univ.filter fun k : Fin 60 => b k = true) = T.image f1 ∪ T.image f2 := by
      ext k
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · intro hk
        by_cases hlt : k.val < 30
        · left
          refine ⟨(k.val : ZMod 30), ?_, Fin.ext (by simp [f1, ZMod.val_cast_of_lt hlt])⟩
          have hv : ((k.val : ZMod 30)).val = k.val := ZMod.val_cast_of_lt hlt
          simpa [c, hv] using hk
        · right
          have hlt2 : k.val - 30 < 30 := by omega
          have hv : (((k.val - 30 : ℕ) : ZMod 30)).val = k.val - 30 := ZMod.val_cast_of_lt hlt2
          refine ⟨((k.val - 30 : ℕ) : ZMod 30), ?_, Fin.ext (by simp [f2, hv]; omega)⟩
          have hp := hper ((k.val - 30 : ℕ) : ZMod 30)
          have heq : (⟨(((k.val - 30 : ℕ) : ZMod 30)).val + 30, by omega⟩ : Fin 60) = k :=
            Fin.ext (by change (((k.val - 30 : ℕ) : ZMod 30)).val + 30 = k.val; rw [hv]; omega)
          have hbk : b k = c ((k.val - 30 : ℕ) : ZMod 30) := by
            rw [← hp]; exact congrArg b heq.symm
          rw [← hbk]; exact hk
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact hj
        · rw [hper j]; exact hj
    have hdj : Disjoint (T.image f1) (T.image f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp [f1, f2] at this
      have := ZMod.val_lt i; omega
    have hinj1 : Function.Injective f1 := fun i j h =>
      ZMod.val_injective 30 (by simpa [f1] using congrArg Fin.val h)
    have hinj2 : Function.Injective f2 := fun i j h =>
      ZMod.val_injective 30 (by have := congrArg Fin.val h; simp [f2] at this; omega)
    rw [hsplit, Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2] at hb_cnt
    change #T = 11; omega
  have hc_tr : #(Finset.univ.filter fun k : ZMod 30 => c k = true ∧ c (k + 1) = false) ≤ 1 := by
    let Tr := Finset.univ.filter fun k : ZMod 30 => c k = true ∧ c (k + 1) = false
    let f1 : ZMod 30 → ZMod 61 := fun k => (2 : ZMod 61) ^ k.val
    let f2 : ZMod 30 → ZMod 61 := fun k => (2 : ZMod 61) ^ (k.val + 30)
    have h1_sub : Tr.image f1 ⊆ S.filter fun s => 2 * s ∉ S := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      rcases (Finset.mem_filter.1 hk).2 with ⟨hkt, hkf⟩
      refine Finset.mem_filter.2 ⟨by simpa [c, b] using hkt, ?_⟩
      intro hm
      have hklt := ZMod.val_lt k
      by_cases hk29 : k.val < 29
      · have hsucc : (k + 1).val = k.val + 1 := by
          have : k + 1 = ((k.val + 1 : ℕ) : ZMod 30) := by push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_cast_of_lt (by omega)]
        have hmem : (2 : ZMod 61) ^ (k + 1).val ∈ S := by
          rw [hsucc, pow_succ']; simpa [mul_comm, f1] using hm
        have : c (k + 1) = true := by simpa [c, b] using hmem
        simp [this] at hkf
      · have hk29' : k.val = 29 := by omega
        have hk0 : (k + 1).val = 0 := by
          have : k + 1 = ((k.val + 1 : ℕ) : ZMod 30) := by push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, hk29']; rfl
        have hm' : (2 : ZMod 61) ^ 30 ∈ S := by
          have : (2 : ZMod 61) ^ 30 = 2 * f1 k := by simp [f1, hk29']; ring
          rw [this]; exact hm
        have hm0 : (2 : ZMod 61) ^ 0 ∈ S := by
          rw [pow_zero]; have := hneg _ hm'; rw [hpow30] at this; simpa using this
        have : c (k + 1) = true := by simpa [c, b, hk0] using hm0
        simp [this] at hkf
    have h2_sub : Tr.image f2 ⊆ S.filter fun s => 2 * s ∉ S := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      have h1 := h1_sub (Finset.mem_image_of_mem f1 hk)
      rcases Finset.mem_filter.1 h1 with ⟨hS1, hS2⟩
      have hf2 : f2 k = -(f1 k) := hpow_add30 k
      rw [hf2]
      refine Finset.mem_filter.2 ⟨hneg _ hS1, fun hm => hS2 ?_⟩
      have := hneg _ hm; simpa using this
    have hdj : Disjoint (Tr.image f1) (Tr.image f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨j, _, hj⟩
      have hi := ZMod.val_lt i; have hjlt := ZMod.val_lt j
      have := hpow_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val + 30, by omega⟩) hj.symm
      have := congrArg Fin.val this; simp at this; omega
    have hinj1 : Function.Injective f1 := fun i j h => by
      have hi := ZMod.val_lt i; have hjlt := ZMod.val_lt j
      have := hpow_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h
      exact ZMod.val_injective 30 (by simpa using congrArg Fin.val this)
    have hinj2 : Function.Injective f2 := fun i j h => by
      have hi := ZMod.val_lt i; have hjlt := ZMod.val_lt j
      have := hpow_inj (a₁ := ⟨i.val + 30, by omega⟩) (a₂ := ⟨j.val + 30, by omega⟩) h
      have := congrArg Fin.val this; simp at this; exact ZMod.val_injective 30 (by omega)
    have hle := Finset.card_le_card (Finset.union_subset h1_sub h2_sub)
    rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2] at hle
    change #Tr ≤ 1; omega
  obtain ⟨s, hs⟩ := arc_of_period30 c hc_cnt hc_tr
  have hs_ne : (2 : ZMod 61) ^ s.val ≠ 0 := by
    have hne : ∀ t : ZMod 30, (2 : ZMod 61) ^ t.val ≠ 0 := by decide +kernel
    exact hne s
  refine ⟨(2 : ZMod 61) ^ s.val, hs_ne, ?_⟩
  ext x
  constructor
  · intro hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    obtain ⟨k, rfl⟩ := hpow_surj x hx0
    have hpow_mod : ∀ (a b : ℕ), a % 30 = b % 30 →
        (2 : ZMod 61) ^ a = (2 : ZMod 61) ^ b ∨ (2 : ZMod 61) ^ a = -((2 : ZMod 61) ^ b) := by
      intro a b hab
      have h1 : ∀ n : ℕ, (2 : ZMod 61) ^ n = (2 : ZMod 61) ^ (n % 30) ∨
          (2 : ZMod 61) ^ n = -((2 : ZMod 61) ^ (n % 30)) := by
        intro n
        have hdiv : n = 30 * (n / 30) + n % 30 := (Nat.div_add_mod n 30).symm
        rw [hdiv, pow_add, pow_mul, hpow30]
        rcases Nat.even_or_odd (n / 30) with ⟨t, ht⟩ | ⟨t, ht⟩
        · left; rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num
        · right; rw [ht, pow_succ, pow_mul]; norm_num
      rcases h1 a with ha | ha <;> rcases h1 b with hb | hb <;> rw [hab] at ha
      · left; rw [ha, hb]
      · right; rw [ha, hb]; ring
      · right; rw [ha, hb]
      · left; rw [ha, hb]
    let k30 : ZMod 30 := (k.val : ZMod 30)
    have hk30_val : k30.val = k.val % 30 := ZMod.val_natCast (n := 30) k.val
    have hck : c k30 = true := by
      by_cases hk : k.val < 30
      · have hv : k30.val = k.val := by rw [hk30_val, Nat.mod_eq_of_lt hk]
        simpa [c, b, hv] using hx
      · have hv : k30.val = k.val - 30 := by rw [hk30_val]; omega
        have hp := hper k30
        have heq : (⟨k30.val + 30, by have := ZMod.val_lt k30; omega⟩ : Fin 60) = k :=
          Fin.ext (by change k30.val + 30 = k.val; rw [hv]; omega)
        have hbk : b k = c k30 := by rw [← hp]; exact congrArg b heq.symm
        rw [← hbk]; simpa [b] using hx
    have hlt : (k30 - s).val < 11 := (hs k30).1 hck
    have hmod : (s.val + (k30 - s).val) % 30 = k.val % 30 := by
      have h1 : ((s.val + (k30 - s).val : ℕ) : ZMod 30) = k30 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, hk30_val] at h2
    rcases hpow_mod (s.val + (k30 - s).val) k.val hmod with heq | heq
    · refine Finset.mem_image.2 ⟨(2 : ZMod 61) ^ (k30 - s).val,
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k30 - s).val, Finset.mem_range.2 hlt, rfl⟩), ?_⟩
      rw [← pow_add, heq]
    · refine Finset.mem_image.2 ⟨-((2 : ZMod 61) ^ (k30 - s).val),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(k30 - s).val, Finset.mem_range.2 hlt, rfl⟩), ?_⟩
      rw [mul_neg, ← pow_add, heq, neg_neg]
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    have hmem_pow : ∀ j < 11, (2 : ZMod 61) ^ s.val * (2 : ZMod 61) ^ j ∈ S := by
      intro j hj
      rw [← pow_add]
      let k30 : ZMod 30 := s + (j : ZMod 30)
      have hsub_val : (k30 - s).val = j := by
        rw [show k30 - s = (j : ZMod 30) by simp [k30], ZMod.val_cast_of_lt (by omega)]
      have hck : c k30 = true := (hs k30).2 (by rw [hsub_val]; exact hj)
      have hmem0 : (2 : ZMod 61) ^ k30.val ∈ S := by simpa [c, b] using hck
      have hk30_val : k30.val = (s.val + j) % 30 := by
        have : k30 = ((s.val + j : ℕ) : ZMod 30) := by
          dsimp only [k30]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast]
      have hslt := ZMod.val_lt s
      by_cases hlt30 : s.val + j < 30
      · have : k30.val = s.val + j := by rw [hk30_val, Nat.mod_eq_of_lt hlt30]
        rwa [← this]
      · have : s.val + j = k30.val + 30 := by rw [hk30_val]; omega
        rw [this, pow_add, hpow30]
        simpa using hneg _ hmem0
    rcases Finset.mem_union.1 hy with hy1 | hy2
    · rcases Finset.mem_image.1 hy1 with ⟨j, hj, rfl⟩
      exact hmem_pow j (Finset.mem_range.1 hj)
    · rcases Finset.mem_image.1 hy2 with ⟨j, hj, rfl⟩
      rw [mul_neg]
      exact hneg _ (hmem_pow j (Finset.mem_range.1 hj))

private lemma noSidon5InS61_sound {a b c d : Nat}
    (ha : a ∈ S_unit61_list) (hb : b ∈ S_unit61_list) (hc : c ∈ S_unit61_list) (hd : d ∈ S_unit61_list)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hba : inS61 (b + 61 - a) = true) (hca : inS61 (c + 61 - a) = true) (hcb : inS61 (c + 61 - b) = true)
    (hda : inS61 (d + 61 - a) = true) (hdb : inS61 (d + 61 - b) = true) (hdc : inS61 (d + 61 - c) = true)
    (hsid : (let pts := [0, a, b, c, d]
      let diffs := pts.flatMap fun x =>
        pts.filterMap fun y => if x == y then none else some ((x + 61 - y) % 61)
      listAllDistinct diffs = true)) : False := by
  have hsorted : S_unit61_list.Pairwise (· < ·) := by decide
  have hloop4 : ∀ (x y z : Nat) (L : List Nat), sidonLoop4 x y z L = true →
      ∀ w ∈ L, inS61 (w + 61 - x) = true → inS61 (w + 61 - y) = true → inS61 (w + 61 - z) = true →
        (let pts := [0, x, y, z, w]
         let diffs := pts.flatMap fun u =>
           pts.filterMap fun v => if u == v then none else some ((u + 61 - v) % 61)
         listAllDistinct diffs ≠ true) := by
    intro x y z L
    induction L with
    | nil => intro _ w hw; simp at hw
    | cons u r ih =>
      intro h w hw hwx hwy hwz
      simp only [sidonLoop4] at h
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hwr
      · simp only [hwx, hwy, hwz, Bool.and_self, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        dsimp only; rw [h.1]; exact Bool.false_ne_true
      · apply ih _ w hwr hwx hwy hwz
        by_cases hc' : (inS61 (u + 61 - x) && inS61 (u + 61 - y) && inS61 (u + 61 - z)) = true
        · simp only [hc', ↓reduceIte, Bool.and_eq_true] at h; exact h.2
        · simp only [hc', Bool.false_eq_true, ↓reduceIte] at h; exact h
  have hloop3 : ∀ (x y : Nat) (L : List Nat), L.Pairwise (· < ·) → sidonLoop3 x y L = true →
      ∀ z w, z ∈ L → w ∈ L → z < w →
        inS61 (z + 61 - x) = true → inS61 (z + 61 - y) = true →
        inS61 (w + 61 - x) = true → inS61 (w + 61 - y) = true → inS61 (w + 61 - z) = true →
        (let pts := [0, x, y, z, w]
         let diffs := pts.flatMap fun u =>
           pts.filterMap fun v => if u == v then none else some ((u + 61 - v) % 61)
         listAllDistinct diffs ≠ true) := by
    intro x y L
    induction L with
    | nil => intro _ _ z _ hz; simp at hz
    | cons u r ih =>
      intro hp h z w hz hw hzw hzx hzy hwx hwy hwz
      rw [List.pairwise_cons] at hp
      simp only [sidonLoop3] at h
      simp only [List.mem_cons] at hz hw
      rcases hz with rfl | hzr
      · rcases hw with rfl | hwr
        · omega
        · simp only [hzx, hzy, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at h
          exact hloop4 x y z r h.1 w hwr hwx hwy hwz
      · rcases hw with rfl | hwr
        · have := hp.1 z hzr; omega
        · apply ih hp.2 _ z w hzr hwr hzw hzx hzy hwx hwy hwz
          by_cases hc' : (inS61 (u + 61 - x) && inS61 (u + 61 - y)) = true
          · simp only [hc', ↓reduceIte, Bool.and_eq_true] at h; exact h.2
          · simp only [hc', Bool.false_eq_true, ↓reduceIte] at h; exact h
  have hloop2 : ∀ (x : Nat) (L : List Nat), L.Pairwise (· < ·) → sidonLoop2 x L = true →
      ∀ y z w, y ∈ L → z ∈ L → w ∈ L → y < z → z < w →
        inS61 (y + 61 - x) = true → inS61 (z + 61 - x) = true → inS61 (z + 61 - y) = true →
        inS61 (w + 61 - x) = true → inS61 (w + 61 - y) = true → inS61 (w + 61 - z) = true →
        (let pts := [0, x, y, z, w]
         let diffs := pts.flatMap fun u =>
           pts.filterMap fun v => if u == v then none else some ((u + 61 - v) % 61)
         listAllDistinct diffs ≠ true) := by
    intro x L
    induction L with
    | nil => intro _ _ y _ _ hy; simp at hy
    | cons u r ih =>
      intro hp h y z w hy hz hw hyz hzw hyx hzx hzy hwx hwy hwz
      rw [List.pairwise_cons] at hp
      simp only [sidonLoop2] at h
      simp only [List.mem_cons] at hy hz hw
      rcases hy with rfl | hyr
      · rcases hz with rfl | hzr
        · omega
        · rcases hw with rfl | hwr
          · omega
          · simp only [hyx, ↓reduceIte, Bool.and_eq_true] at h
            exact hloop3 x y r hp.2 h.1 z w hzr hwr hzw hzx hzy hwx hwy hwz
      · rcases hz with rfl | hzr
        · have := hp.1 y hyr; omega
        · rcases hw with rfl | hwr
          · have := hp.1 y hyr; omega
          · apply ih hp.2 _ y z w hyr hzr hwr hyz hzw hyx hzx hzy hwx hwy hwz
            by_cases hc' : inS61 (u + 61 - x) = true
            · simp only [hc', ↓reduceIte, Bool.and_eq_true] at h; exact h.2
            · simp only [hc', Bool.false_eq_true, ↓reduceIte] at h; exact h
  have hloop1 : ∀ (L : List Nat), L.Pairwise (· < ·) → sidonLoop1 L = true →
      ∀ x y z w, x ∈ L → y ∈ L → z ∈ L → w ∈ L → x < y → y < z → z < w →
        inS61 (y + 61 - x) = true → inS61 (z + 61 - x) = true → inS61 (z + 61 - y) = true →
        inS61 (w + 61 - x) = true → inS61 (w + 61 - y) = true → inS61 (w + 61 - z) = true →
        (let pts := [0, x, y, z, w]
         let diffs := pts.flatMap fun u =>
           pts.filterMap fun v => if u == v then none else some ((u + 61 - v) % 61)
         listAllDistinct diffs ≠ true) := by
    intro L
    induction L with
    | nil => intro _ _ x _ _ _ hx; simp at hx
    | cons u r ih =>
      intro hp h x y z w hx hy hz hw hxy hyz hzw hyx hzx hzy hwx hwy hwz
      rw [List.pairwise_cons] at hp
      simp only [sidonLoop1, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hx hy hz hw
      rcases hx with rfl | hxr
      · rcases hy with rfl | hyr
        · omega
        · rcases hz with rfl | hzr
          · omega
          · rcases hw with rfl | hwr
            · omega
            · exact hloop2 x r hp.2 h.1 y z w hyr hzr hwr hyz hzw hyx hzx hzy hwx hwy hwz
      · rcases hy with rfl | hyr
        · have := hp.1 x hxr; omega
        · rcases hz with rfl | hzr
          · have := hp.1 x hxr; omega
          · rcases hw with rfl | hwr
            · have := hp.1 x hxr; omega
            · exact ih hp.2 h.2 x y z w hxr hyr hzr hwr hxy hyz hzw hyx hzx hzy hwx hwy hwz
  exact hloop1 S_unit61_list hsorted noSidon5InS61_true a b c d ha hb hc hd hab hbc hcd hba hca hcb hda hdb hdc hsid

private lemma no_sidon5_in_S_unit61 (B : Finset (ZMod 61)) (hB : #B = 5)
    (hdiff_in : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x - y ∈ S_unit61)
    (hdiff_inj : Set.InjOn (fun p : ZMod 61 × ZMod 61 => p.1 - p.2) (B.offDiag : Set (ZMod 61 × ZMod 61))) :
    False := by
  classical
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 (by omega : 0 < #B)
  let B' := B.image fun x => x - b0
  have hB'card : #B' = 5 := by
    rw [Finset.card_image_of_injective B (sub_left_injective), hB]
  have h0B' : (0 : ZMod 61) ∈ B' := Finset.mem_image.2 ⟨b0, hb0, sub_self b0⟩
  have hB'diff_in : ∀ x ∈ B', ∀ y ∈ B', x ≠ y → x - y ∈ S_unit61 := by
    intro x hx y hy hxy
    rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (by rw [h])
    have : (u - b0) - (v - b0) = u - v := by ring
    rw [this]; exact hdiff_in u hu v hv huv
  have hB'diff_inj : Set.InjOn (fun p : ZMod 61 × ZMod 61 => p.1 - p.2) (B'.offDiag : Set (ZMod 61 × ZMod 61)) := by
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨hq1, hq2, hqne⟩
    rcases Finset.mem_image.1 hp1 with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.1 hq1 with ⟨u2, hu2, rfl⟩
    rcases Finset.mem_image.1 hq2 with ⟨v2, hv2, rfl⟩
    have h1 : u1 ≠ v1 := fun h => hpne (by rw [h])
    have h2 : u2 ≠ v2 := fun h => hqne (by rw [h])
    have heq' : u1 - v1 = u2 - v2 := by
      change (u1 - b0) - (v1 - b0) = (u2 - b0) - (v2 - b0) at heq
      linear_combination heq
    have huv := @hdiff_inj (u1, v1) (Finset.mem_coe.2 (Finset.mem_offDiag.2 ⟨hu1, hv1, h1⟩))
      (u2, v2) (Finset.mem_coe.2 (Finset.mem_offDiag.2 ⟨hu2, hv2, h2⟩)) heq'
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    rfl
  let V := (B'.erase 0).image ZMod.val
  have hVcard : #V = 4 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective 61), Finset.card_erase_of_mem h0B', hB'card]
  have hLlen : (V.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hVcard]
  have hLle : (V.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort V (· ≤ ·)
  have hLnd : (V.sort (· ≤ ·)).Nodup := Finset.sort_nodup V (· ≤ ·)
  have hLsorted : (V.sort (· ≤ ·)).Pairwise (· < ·) := by
    exact hLle.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) hLnd
  rcases hLeq : V.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [hLeq] at hLlen
  rw [hLeq] at hLsorted
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hLsorted
  have hab : a < b := hLsorted.1.1
  have hbc : b < c := hLsorted.2.1.1
  have hcd : c < d := hLsorted.2.2.1
  have hmemV : ∀ x ∈ [a, b, c, d], x ∈ V := fun x hx => by
    have : x ∈ V.sort (· ≤ ·) := by rw [hLeq]; exact hx
    exact (Finset.mem_sort (· ≤ ·)).1 this
  have hcast_mem : ∀ x ∈ [a, b, c, d], (x : ZMod 61) ∈ B' ∧ (x : ZMod 61) ≠ 0 ∧ x < 61 := by
    intro x hx
    rcases Finset.mem_image.1 (hmemV x hx) with ⟨z, hz, rfl⟩
    rcases Finset.mem_erase.1 hz with ⟨hz0, hzB'⟩
    exact ⟨by simpa using hzB', by simpa using hz0, ZMod.val_lt z⟩
  have hmemS : ∀ x ∈ [a, b, c, d], x ∈ S_unit61_list := by
    intro x hx
    obtain ⟨hxB', hx0, hx61⟩ := hcast_mem x hx
    have h1 : (x : ZMod 61) ∈ S_unit61 := by
      simpa using hB'diff_in (x : ZMod 61) hxB' 0 h0B' hx0
    have h2 : inS61 ((x : ZMod 61).val) = true := (inS61_iff _).2 h1
    rw [ZMod.val_cast_of_lt hx61] at h2
    simp only [inS61, Nat.mod_eq_of_lt hx61] at h2
    exact List.contains_iff_mem.1 h2
  have hdiff_inS : ∀ x y, x ∈ [a, b, c, d] → y ∈ [a, b, c, d] → x < y → inS61 (y + 61 - x) = true := by
    intro x y hx hy hxy
    obtain ⟨hxB', _, hx61⟩ := hcast_mem x hx
    obtain ⟨hyB', _, hy61⟩ := hcast_mem y hy
    have hne : (y : ZMod 61) ≠ (x : ZMod 61) := fun h => by
      have := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt hy61, ZMod.val_cast_of_lt hx61] at this; omega
    have h1 := (inS61_iff _).2 (hB'diff_in _ hyB' _ hxB' hne)
    have hval : ((y : ZMod 61) - (x : ZMod 61)).val = (y + 61 - x) % 61 := by
      have hcast : (((y + 61 - x : ℕ) : ZMod 61)) = (y : ZMod 61) - (x : ZMod 61) := by
        have hadd : (y + 61 - x) + x = y + 61 := by omega
        have := congrArg (Nat.cast (R := ZMod 61)) hadd
        push_cast at this
        have h61 : (61 : ZMod 61) = 0 := rfl
        rw [h61, add_zero] at this
        linear_combination this
      rw [← hcast, ZMod.val_natCast]
    simpa [inS61, hval] using h1
  have hsid : (let pts := [0, a, b, c, d]
      let diffs := pts.flatMap fun x =>
        pts.filterMap fun y => if x == y then none else some ((x + 61 - y) % 61)
      listAllDistinct diffs = true) := by
    let pts := [0, a, b, c, d]
    let diffs := pts.flatMap fun x =>
      pts.filterMap fun y => if x == y then none else some ((x + 61 - y) % 61)
    have hlen : diffs.length = 20 := by
      have ha0 : 0 < a := by
        obtain ⟨_, ha0', _⟩ := hcast_mem a (by simp)
        by_contra h; have : a = 0 := by omega
        subst this; exact ha0' rfl
      have hne : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by omega
      simp [diffs, pts, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2, Ne.symm]
    have htoFinset_card : diffs.toFinset.card = 20 := by
      have hsub : (B'.offDiag.image fun p => (p.1 - p.2).val) ⊆ diffs.toFinset := by
        intro v hv
        rcases Finset.mem_image.1 hv with ⟨⟨u, w⟩, huw, rfl⟩
        rcases Finset.mem_offDiag.1 huw with ⟨huB', hwB', huw_ne⟩
        have hmem_pts : ∀ z ∈ B', z.val ∈ pts := by
          intro z hz
          by_cases hz0 : z = 0
          · subst hz0; simp [pts]
          · have hzV : z.val ∈ V := Finset.mem_image.2 ⟨z, Finset.mem_erase.2 ⟨hz0, hz⟩, rfl⟩
            have hzL : z.val ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hzV
            rw [hLeq] at hzL; exact List.mem_cons_of_mem 0 hzL
        have hu_pts := hmem_pts u huB'
        have hw_pts := hmem_pts w hwB'
        have hval_ne : u.val ≠ w.val := fun h => huw_ne (ZMod.val_injective 61 h)
        have hval_eq : (u - w).val = (u.val + 61 - w.val) % 61 := by
          have hcast : ((u.val + 61 - w.val : ℕ) : ZMod 61) = u - w := by
            have hw61 := ZMod.val_lt w
            have hadd : (u.val + 61 - w.val) + w.val = u.val + 61 := by omega
            have h := congrArg (Nat.cast (R := ZMod 61)) hadd
            push_cast at h
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, show (61 : ZMod 61) = 0 from rfl, add_zero] at h
            linear_combination h
          rw [← hcast, ZMod.val_natCast]
        rw [List.mem_toFinset, hval_eq]
        simp only [diffs, List.mem_flatMap, List.mem_filterMap]
        exact ⟨u.val, hu_pts, w.val, hw_pts, by simp [hval_ne]⟩
      have hcard_img : #(B'.offDiag.image fun p => (p.1 - p.2).val) = 20 := by
        rw [Finset.card_image_of_injOn (fun p hp q hq h =>
          hB'diff_inj hp hq (ZMod.val_injective 61 h)), Finset.offDiag_card, hB'card]
      have h1 : 20 ≤ diffs.toFinset.card := hcard_img ▸ Finset.card_le_card hsub
      have h2 : diffs.toFinset.card ≤ diffs.length := List.toFinset_card_le diffs
      omega
    have hallD : ∀ L : List Nat, L.toFinset.card = L.length → listAllDistinct L = true := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hcard
        simp only [List.toFinset_cons, List.length_cons] at hcard
        by_cases hx : x ∈ xs
        · have hx' : x ∈ xs.toFinset := List.mem_toFinset.2 hx
          rw [Finset.insert_eq_of_mem hx'] at hcard
          have hle := List.toFinset_card_le xs
          omega
        · have hx' : x ∉ xs.toFinset := fun h => hx (List.mem_toFinset.1 h)
          rw [Finset.card_insert_of_notMem hx'] at hcard
          have hcf : xs.contains x = false := by
            cases hc : xs.contains x
            · rfl
            · exact absurd (List.contains_iff_mem.1 hc) hx
          simp only [listAllDistinct, hcf, Bool.not_false, Bool.true_and]
          exact ih (by omega)
    exact hallD diffs (by omega)
  exact noSidon5InS61_sound (hmemS a (by simp)) (hmemS b (by simp)) (hmemS c (by simp)) (hmemS d (by simp))
    hab hbc hcd (hdiff_inS a b (by simp) (by simp) hab) (hdiff_inS a c (by simp) (by simp) (hab.trans hbc))
    (hdiff_inS b c (by simp) (by simp) hbc) (hdiff_inS a d (by simp) (by simp) ((hab.trans hbc).trans hcd))
    (hdiff_inS b d (by simp) (by simp) (hbc.trans hcd)) (hdiff_inS c d (by simp) (by simp) hcd) hsid

private lemma no_valid_122_e2_o5 {A : Finset (ZMod 122)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 122))) (hA : #A = 7)
    (hE : #(A.filter fun a => a.val % 2 = 0) = 2) (hO : #(A.filter fun a => a.val % 2 = 1) = 5) :
    False := by
  classical
  have hQ4 : #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp h4
    rcases Finset.mem_offDiag.1 hp with ⟨h1, h2, h12⟩
    have h20 : 2 * (p.1 - p.2) = 0 := by
      have : ∀ x : ZMod 122, 2 * (2 * x) = 0 → 2 * x = 0 := by decide +kernel
      exact this (p.1 - p.2) h4
    exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination h20))
  have hmast := master_ineq_card7 (by omega : 0 < 122) hv hinj hA
  rw [hQ4] at hmast
  let U := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hUeven : Even #U := by
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩,
      fun h => hne (Prod.mk.inj h).1.symm⟩
    rintro ⟨u, hu, v, hv', heq⟩
    exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
  have hUle2 : #U ≤ 2 := by
    change 714 + 6 * #U ≤ 6 * 122 + 3 * 0 at hmast
    rcases hUeven with ⟨t, ht⟩; omega
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  let halve : ZMod 122 → ZMod 61 := fun x => ((x.val / 2 : ℕ) : ZMod 61)
  have hhalve_even_inj : ∀ x y : ZMod 122, x.val % 2 = 0 → y.val % 2 = 0 → halve x = halve y → x = y := by
    intro x y hx hy heq
    have hlt1 : x.val / 2 < 61 := by have := ZMod.val_lt x; omega
    have hlt2 : y.val / 2 < 61 := by have := ZMod.val_lt y; omega
    have hv := congrArg ZMod.val heq
    dsimp only [halve] at hv
    rw [ZMod.val_cast_of_lt hlt1, ZMod.val_cast_of_lt hlt2] at hv
    exact ZMod.val_injective 122 (by omega)
  have hhalve_odd_inj : ∀ x y : ZMod 122, x.val % 2 = 1 → y.val % 2 = 1 → halve x = halve y → x = y := by
    intro x y hx hy heq
    have hlt1 : x.val / 2 < 61 := by have := ZMod.val_lt x; omega
    have hlt2 : y.val / 2 < 61 := by have := ZMod.val_lt y; omega
    have hv := congrArg ZMod.val heq
    dsimp only [halve] at hv
    rw [ZMod.val_cast_of_lt hlt1, ZMod.val_cast_of_lt hlt2] at hv
    exact ZMod.val_injective 122 (by omega)
  have hhalve_sub : ∀ x y : ZMod 122, x.val % 2 = y.val % 2 → halve (x - y) = halve x - halve y := by
    intro x y hpar
    have hxy : (x - y).val + y.val ≡ x.val [MOD 122] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
    have hsub_ev : (x - y).val % 2 = 0 := by
      rw [val_sub_mod_two (by omega : 0 < 122) (by decide : 122 % 2 = 0)]; omega
    have h1 : 2 * ((x - y).val / 2 + y.val / 2) ≡ 2 * (x.val / 2) [MOD 122] := by
      have hx_eq : 2 * (x.val / 2) + x.val % 2 = x.val := by omega
      have hy_eq : 2 * (y.val / 2) + y.val % 2 = y.val := by omega
      have hxy_eq : 2 * ((x - y).val / 2) = (x - y).val := by omega
      have h2 : 2 * ((x - y).val / 2 + y.val / 2) + x.val % 2 = (x - y).val + y.val := by omega
      have h3 : 2 * (x.val / 2) + x.val % 2 = x.val := hx_eq
      exact Nat.ModEq.add_right_cancel' (x.val % 2) (by rw [h2, h3]; exact hxy)
    have hdiv : ((x - y).val / 2 + y.val / 2) ≡ (x.val / 2) [MOD 61] := by
      rw [Nat.modEq_iff_dvd] at h1 ⊢
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, by omega⟩
    have hcast : (((x - y).val / 2 + y.val / 2 : ℕ) : ZMod 61) = ((x.val / 2 : ℕ) : ZMod 61) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 hdiv
    push_cast at hcast
    dsimp only [halve]
    linear_combination hcast
  have hhalve_neg : ∀ x : ZMod 122, x.val % 2 = 0 → halve (-x) = -halve x := by
    intro x hx
    have := hhalve_sub 0 x (by simp [hx])
    simpa [halve] using this
  have hhalve_two : ∀ x : ZMod 122, x.val % 2 = 0 → halve (2 * x) = 2 * halve x := by
    intro x hx
    have h1 : (2 * x).val = (2 * x.val) % 122 := by
      rw [← ZMod.val_natCast]; push_cast; rw [ZMod.natCast_zmod_val]
    have hxlt := ZMod.val_lt x
    dsimp only [halve]
    rw [h1]
    have hdiv : ((2 * x.val) % 122) / 2 ≡ 2 * (x.val / 2) [MOD 61] := by
      change (((2 * x.val) % 122) / 2) % 61 = (2 * (x.val / 2)) % 61; omega
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hdiv
    push_cast at hcast; exact hcast
  have hhalve_zero : ∀ x : ZMod 122, x.val % 2 = 0 → halve x = 0 → x = 0 := fun x hx h =>
    hhalve_even_inj x 0 hx (by simp) (by simpa [halve] using h)
  let P_same := E.offDiag ∪ O.offDiag
  have hPsame_sub : P_same ⊆ A.offDiag := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_offDiag.1 h with ⟨h1, h2, hne⟩
    · exact Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne⟩
    · exact Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne⟩
  have hPsame_dj : Disjoint E.offDiag O.offDiag := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
    have o1 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
    omega
  have hPsame_card : #P_same = 22 := by
    rw [Finset.card_union_of_disjoint hPsame_dj, Finset.offDiag_card, Finset.offDiag_card, hE, hO]
  have hPsame_ev : ∀ p ∈ P_same, (p.1 - p.2).val % 2 = 0 := by
    intro p hp
    rw [val_sub_mod_two (by omega : 0 < 122) (by decide : 122 % 2 = 0)]
    rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_offDiag.1 h with ⟨h1, h2, _⟩
    · have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    · have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  let S : Finset (ZMod 61) := P_same.image fun p => halve (p.1 - p.2)
  have hmap_inj : Set.InjOn (fun p : ZMod 122 × ZMod 122 => halve (p.1 - p.2)) (P_same : Set (ZMod 122 × ZMod 122)) := by
    intro p hp q hq heq
    have hpS := Finset.mem_coe.1 hp
    have hqS := Finset.mem_coe.1 hq
    have hdiff := hhalve_even_inj _ _ (hPsame_ev p hpS) (hPsame_ev q hqS) heq
    obtain ⟨a1, a2, ha12⟩ := Finset.mem_offDiag.1 (hPsame_sub hpS)
    obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.1 (hPsame_sub hqS)
    have := uniq_diff_of_inj hv hinj a1 a2 b1 b2 ha12 hdiff
    exact Prod.ext this.1 this.2
  have hScard : #S = 22 := by rw [Finset.card_image_of_injOn hmap_inj, hPsame_card]
  have hS0 : (0 : ZMod 61) ∉ S := by
    intro h
    rcases Finset.mem_image.1 h with ⟨p, hp, hp0⟩
    have hdiff0 := hhalve_zero _ (hPsame_ev p hp) hp0
    exact (Finset.mem_offDiag.1 (hPsame_sub hp)).2.2 (sub_eq_zero.1 hdiff0)
  have hSneg : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨p, hp, rfl⟩
    have hsw : p.swap ∈ P_same := by
      rcases Finset.mem_union.1 hp with h | h <;> rcases Finset.mem_offDiag.1 h with ⟨h1, h2, hne⟩
      · exact Finset.mem_union_left _ (Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩)
    refine Finset.mem_image.2 ⟨p.swap, hsw, ?_⟩
    rw [show p.swap.1 - p.swap.2 = -(p.1 - p.2) by dsimp; ring, hhalve_neg _ (hPsame_ev p hp)]
  have hSexit : #(S.filter fun s => 2 * s ∉ S) ≤ 2 := by
    have hsub : (S.filter fun s => 2 * s ∉ S) ⊆ U.image fun p => halve (p.1 - p.2) := by
      intro s hs
      rcases Finset.mem_filter.1 hs with ⟨hsS, h2s⟩
      rcases Finset.mem_image.1 hsS with ⟨p, hp, rfl⟩
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hPsame_sub hp, ?_⟩, rfl⟩
      rintro ⟨u, hu, v, hv', huv⟩
      have hne : u ≠ v := fun h => by
        subst h
        rcases Finset.mem_offDiag.1 (hPsame_sub hp) with ⟨hp1, hp2, hpne⟩
        exact hpne (mul_two_eq_of_inj hinj hp1 hp2 (by linear_combination huv))
      have hev_uv : (u - v).val % 2 = 0 := by
        rw [← huv]; exact val_two_mul_mod_two (by omega) (by decide) _
      have hpar : (u.val + v.val) % 2 = 0 := by
        rwa [val_sub_mod_two (by omega : 0 < 122) (by decide : 122 % 2 = 0)] at hev_uv
      have huv_mem : (u, v) ∈ P_same := by
        by_cases hu0 : u.val % 2 = 0
        · have hv0 : v.val % 2 = 0 := by omega
          exact Finset.mem_union_left _ (Finset.mem_offDiag.2
            ⟨Finset.mem_filter.2 ⟨hu, hu0⟩, Finset.mem_filter.2 ⟨hv', hv0⟩, hne⟩)
        · have hu1 : u.val % 2 = 1 := by omega
          have hv1 : v.val % 2 = 1 := by omega
          exact Finset.mem_union_right _ (Finset.mem_offDiag.2
            ⟨Finset.mem_filter.2 ⟨hu, hu1⟩, Finset.mem_filter.2 ⟨hv', hv1⟩, hne⟩)
      apply h2s
      refine Finset.mem_image.2 ⟨(u, v), huv_mem, ?_⟩
      rw [← huv, hhalve_two _ (hPsame_ev p hp)]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hUle2)
  obtain ⟨c, hc0, hS_eq⟩ := S_eq_mul_S_unit61 S hS0 hScard hSneg hSexit
  haveI : Fact (Nat.Prime 61) := ⟨by decide⟩
  let B : Finset (ZMod 61) := O.image fun x => c⁻¹ * halve x
  have hBcard : #B = 5 := by
    rw [Finset.card_image_of_injOn, hO]
    intro x hx y hy hxy
    have hxO := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hyO := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hmul : halve x = halve y := by
      have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
      have := congrArg (c * ·) hxy
      simpa [← mul_assoc, hc1] using this
    exact hhalve_odd_inj x y hxO hyO hmul
  have hBdiff_in : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x - y ∈ S_unit61 := by
    intro x hx y hy hxy
    rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨v, hv', rfl⟩
    have huv : u ≠ v := fun h => hxy (by rw [h])
    have huO := (Finset.mem_filter.1 hu).2
    have hvO := (Finset.mem_filter.1 hv').2
    have hmemS : halve (u - v) ∈ S :=
      Finset.mem_image.2 ⟨(u, v), Finset.mem_union_right _ (Finset.mem_offDiag.2 ⟨hu, hv', huv⟩), rfl⟩
    rw [hS_eq] at hmemS
    rcases Finset.mem_image.1 hmemS with ⟨t, ht, hct⟩
    have hEq : c⁻¹ * halve u - c⁻¹ * halve v = t := by
      have h1 : halve u - halve v = c * t := by rw [← hhalve_sub u v (by omega)]; exact hct.symm
      have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
      calc c⁻¹ * halve u - c⁻¹ * halve v = c⁻¹ * (halve u - halve v) := by ring
        _ = c⁻¹ * (c * t) := by rw [h1]
        _ = (c⁻¹ * c) * t := by ring
        _ = t := by rw [hc1, one_mul]
    rwa [hEq]
  have hBdiff_inj : Set.InjOn (fun p : ZMod 61 × ZMod 61 => p.1 - p.2) (B.offDiag : Set (ZMod 61 × ZMod 61)) := by
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨hq1, hq2, hqne⟩
    rcases Finset.mem_image.1 hp1 with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.1 hq1 with ⟨u2, hu2, rfl⟩
    rcases Finset.mem_image.1 hq2 with ⟨v2, hv2, rfl⟩
    have hu1v1 : u1 ≠ v1 := fun h => hpne (by rw [h])
    have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
    have hhalve_eq : halve (u1 - v1) = halve (u2 - v2) := by
      rw [hhalve_sub u1 v1 (by rw [(Finset.mem_filter.1 hu1).2, (Finset.mem_filter.1 hv1).2]),
        hhalve_sub u2 v2 (by rw [(Finset.mem_filter.1 hu2).2, (Finset.mem_filter.1 hv2).2])]
      change c⁻¹ * halve u1 - c⁻¹ * halve v1 = c⁻¹ * halve u2 - c⁻¹ * halve v2 at heq
      have hmul := congrArg (c * ·) heq
      linear_combination hmul - (halve u1 - halve v1 - (halve u2 - halve v2)) * hc1
    have hdiff_eq : u1 - v1 = u2 - v2 := by
      have hu1p := (Finset.mem_filter.1 hu1).2
      have hv1p := (Finset.mem_filter.1 hv1).2
      have hu2p := (Finset.mem_filter.1 hu2).2
      have hv2p := (Finset.mem_filter.1 hv2).2
      exact hhalve_even_inj _ _
        (by rw [val_sub_mod_two (by omega : 0 < 122) (by decide)]; omega)
        (by rw [val_sub_mod_two (by omega : 0 < 122) (by decide)]; omega)
        hhalve_eq
    rcases uniq_diff_of_inj hv hinj (Finset.mem_filter.1 hu1).1 (Finset.mem_filter.1 hv1).1
      (Finset.mem_filter.1 hu2).1 (Finset.mem_filter.1 hv2).1 hu1v1 hdiff_eq with ⟨rfl, rfl⟩
    rfl
  exact no_sidon5_in_S_unit61 B hBcard hBdiff_in hBdiff_inj

-- Endgame for N = 120

private def checkMod8Splits120 : Bool :=
  (List.range 3).all fun e00 =>
    (List.range 3).all fun e04 =>
      (List.range 3).all fun e22 =>
        (List.range 3).all fun e26 =>
          if e00 + e04 + e22 + e26 != 2 then true
          else
            (List.range 6).all fun o11 =>
              (List.range 6).all fun o15 =>
                (List.range 6).all fun o33 =>
                  (List.range 6).all fun o37 =>
                    if o11 + o15 + o33 + o37 != 5 then true
                    else
                      let c0 := e00*(e00-1) + e04*(e04-1) + e22*(e22-1) + e26*(e26-1) +
                                o11*(o11-1) + o15*(o15-1) + o33*(o33-1) + o37*(o37-1)
                      let c4 := 2*(e00*e04 + e22*e26 + o11*o15 + o33*o37)
                      let d2 := 2*((e00+e04)*(e22+e26) + (o11+o15)*(o33+o37))
                      if c4 ≤ c0 && d2 ≤ 2*c4 + 2 && 10 ≤ d2 then
                        (c0 == 6) && (o11 == 3 || o15 == 3 || o33 == 3 || o37 == 3)
                      else true

private theorem checkMod8Splits120_true : checkMod8Splits120 = true := by
  decide +kernel

private theorem no_closed_3set_mod120_fin :
    ∀ i j : Fin 14,
      let a : ZMod 120 := ((8 * (i.val + 1) : ℕ) : ZMod 120)
      let b : ZMod 120 := ((8 * (j.val + 1) : ℕ) : ZMod 120)
      let D : List (ZMod 120) := [a, b, b - a, -a, -b, a - b]
      (a ≠ b ∧ a ≠ -a ∧ b ≠ -b ∧ (b - a) ≠ -(b - a) ∧
       a ≠ b - a ∧ a ≠ a - b ∧ b ≠ b - a ∧ b ≠ a - b ∧ a ≠ -b) →
      ¬ (2 * a ∈ D ∧ 2 * b ∈ D ∧ 2 * (b - a) ∈ D) := by
  decide +kernel

private theorem no_closed_3set_mod120 :
    ∀ a b : ZMod 120, a.val % 8 = 0 → b.val % 8 = 0 → a ≠ 0 → b ≠ 0 → a ≠ b →
      a ≠ -a → b ≠ -b → (b - a) ≠ -(b - a) →
      a ≠ b - a → a ≠ a - b → b ≠ b - a → b ≠ a - b → a ≠ -b →
      let D : Finset (ZMod 120) := {a, b, b - a, -a, -b, a - b}
      ¬ (2 * a ∈ D ∧ 2 * b ∈ D ∧ 2 * (b - a) ∈ D) := by
  intro a b ha8 hb8 ha0 hb0 hab haa hbb hba1 hab1 hab2 hbb1 hbb2 hanb D hcl
  dsimp only [D] at hcl
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero a).1 h)
  have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb0 ((ZMod.val_eq_zero b).1 h)
  have ha_lt : a.val < 120 := ZMod.val_lt a
  have hb_lt : b.val < 120 := ZMod.val_lt b
  let i : Fin 14 := ⟨a.val / 8 - 1, by omega⟩
  let j : Fin 14 := ⟨b.val / 8 - 1, by omega⟩
  have hai : a = ((8 * (i.val + 1) : ℕ) : ZMod 120) := by
    have : 8 * (i.val + 1) = a.val := by dsimp [i]; omega
    rw [this, ZMod.natCast_zmod_val]
  have hbj : b = ((8 * (j.val + 1) : ℕ) : ZMod 120) := by
    have : 8 * (j.val + 1) = b.val := by dsimp [j]; omega
    rw [this, ZMod.natCast_zmod_val]
  have hmem : ∀ x : ZMod 120, x ∈ ({a, b, b - a, -a, -b, a - b} : Finset (ZMod 120)) →
      x ∈ ([a, b, b - a, -a, -b, a - b] : List (ZMod 120)) := by
    intro x hx; simpa using hx
  have hspec := no_closed_3set_mod120_fin i j
  dsimp only at hspec
  rw [← hai, ← hbj] at hspec
  exact hspec ⟨hab, haa, hbb, hba1, hab1, hab2, hbb1, hbb2, hanb⟩
    ⟨hmem (2 * a) hcl.1, hmem (2 * b) hcl.2.1, hmem (2 * (b - a)) hcl.2.2⟩

private lemma mod8_sub_120 (x y : ZMod 120) :
    (x - y).val % 8 = (x.val + 8 - y.val % 8) % 8 := by
  have h1 : (x - y).val + y.val ≡ x.val [MOD 120] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
  have h2 : ((x - y).val + y.val) % 8 = x.val % 8 := h1.of_dvd (by decide : 8 ∣ 120)
  omega

private lemma mod4_sub_120 (x y : ZMod 120) :
    (x - y).val % 4 = (x.val + 4 - y.val % 4) % 4 := by
  have := mod8_sub_120 x y; omega

private lemma mul2_m8_120 (x : ZMod 120) :
    (x.val % 8 = 0 → (2 * x).val % 8 = 0) ∧
    (x.val % 8 = 4 → (2 * x).val % 8 = 0) ∧
    (x.val % 4 = 2 → (2 * x).val % 8 = 4) ∧
    (x.val % 2 = 1 → (2 * x).val % 4 = 2) := by
  revert x; decide +kernel

private lemma mul2_inj_m8_120 (x y : ZMod 120) (hm : x.val % 8 = y.val % 8) (heq : 2 * x = 2 * y) :
    x = y := by
  have h2 : 2 * (x - y) = 0 := by linear_combination heq
  have key : ∀ z : ZMod 120, 2 * z = 0 → z.val % 8 = 0 → z = 0 := by decide +kernel
  have hsub8 : (x - y).val % 8 = 0 := by rw [mod8_sub_120 x y]; omega
  exact sub_eq_zero.1 (key (x - y) h2 hsub8)

private lemma mod8_counts_120 (A : Finset (ZMod 120))
    (hE : #(A.filter fun a => a.val % 2 = 0) = 2)
    (hO : #(A.filter fun a => a.val % 2 = 1) = 5) :
    let Cl : ℕ → Finset (ZMod 120) := fun r => A.filter fun a => a.val % 8 = r
    let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 0
    let P4 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4
    let P2 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 2
    let Podd := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
    (#(Cl 0) + #(Cl 4) + #(Cl 2) + #(Cl 6) = 2) ∧
    (#(Cl 1) + #(Cl 5) + #(Cl 3) + #(Cl 7) = 5) ∧
    (#P0 = #(Cl 0) * (#(Cl 0) - 1) + #(Cl 4) * (#(Cl 4) - 1) + #(Cl 2) * (#(Cl 2) - 1) +
           #(Cl 6) * (#(Cl 6) - 1) + #(Cl 1) * (#(Cl 1) - 1) + #(Cl 5) * (#(Cl 5) - 1) +
           #(Cl 3) * (#(Cl 3) - 1) + #(Cl 7) * (#(Cl 7) - 1)) ∧
    (#P4 = 2 * (#(Cl 0) * #(Cl 4) + #(Cl 2) * #(Cl 6) + #(Cl 1) * #(Cl 5) + #(Cl 3) * #(Cl 7))) ∧
    (#P2 = 2 * ((#(Cl 0) + #(Cl 4)) * (#(Cl 2) + #(Cl 6)) +
                (#(Cl 1) + #(Cl 5)) * (#(Cl 3) + #(Cl 7)))) ∧
    (#Podd = 20) := by
  classical
  dsimp only
  let Cl : ℕ → Finset (ZMod 120) := fun r => A.filter fun a => a.val % 8 = r
  let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 0
  let P4 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4
  let P2 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 2
  let Podd := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hmod8_sub := mod8_sub_120
  have hmod4_sub := mod4_sub_120
  have hdisj_Cl : ∀ r1 r2, r1 ≠ r2 → Disjoint (Cl r1) (Cl r2) := fun r1 r2 hne => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hE_sum : #(Cl 0) + #(Cl 4) + #(Cl 2) + #(Cl 6) = 2 := by
    have hcov : Cl 0 ∪ Cl 4 ∪ Cl 2 ∪ Cl 6 = A.filter fun a => a.val % 2 = 0 := by
      ext x; simp only [Cl, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, r⟩ | ⟨h, r⟩) | ⟨h, r⟩) | ⟨h, r⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, r⟩; have : x.val % 8 = 0 ∨ x.val % 8 = 2 ∨ x.val % 8 = 4 ∨ x.val % 8 = 6 := by omega
        rcases this with h0 | h2 | h4 | h6
        · exact Or.inl (Or.inl (Or.inl ⟨h, h0⟩))
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨h, h4⟩))
        · exact Or.inr ⟨h, h6⟩
    have hd1 : Disjoint (Cl 0) (Cl 4) := hdisj_Cl 0 4 (by omega)
    have hd2 : Disjoint (Cl 0 ∪ Cl 4) (Cl 2) :=
      Finset.disjoint_union_left.2 ⟨hdisj_Cl 0 2 (by omega), hdisj_Cl 4 2 (by omega)⟩
    have hd3 : Disjoint (Cl 0 ∪ Cl 4 ∪ Cl 2) (Cl 6) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hdisj_Cl 0 6 (by omega), hdisj_Cl 4 6 (by omega)⟩, hdisj_Cl 2 6 (by omega)⟩
    have hcard_cov : #(Cl 0 ∪ Cl 4 ∪ Cl 2 ∪ Cl 6) = 2 := by rw [hcov, hE]
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at hcard_cov
    exact hcard_cov
  have hO_sum : #(Cl 1) + #(Cl 5) + #(Cl 3) + #(Cl 7) = 5 := by
    have hcov : Cl 1 ∪ Cl 5 ∪ Cl 3 ∪ Cl 7 = A.filter fun a => a.val % 2 = 1 := by
      ext x; simp only [Cl, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, r⟩ | ⟨h, r⟩) | ⟨h, r⟩) | ⟨h, r⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, r⟩; have : x.val % 8 = 1 ∨ x.val % 8 = 3 ∨ x.val % 8 = 5 ∨ x.val % 8 = 7 := by omega
        rcases this with h1 | h3 | h5 | h7
        · exact Or.inl (Or.inl (Or.inl ⟨h, h1⟩))
        · exact Or.inl (Or.inr ⟨h, h3⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨h, h5⟩))
        · exact Or.inr ⟨h, h7⟩
    have hd1 : Disjoint (Cl 1) (Cl 5) := hdisj_Cl 1 5 (by omega)
    have hd2 : Disjoint (Cl 1 ∪ Cl 5) (Cl 3) :=
      Finset.disjoint_union_left.2 ⟨hdisj_Cl 1 3 (by omega), hdisj_Cl 5 3 (by omega)⟩
    have hd3 : Disjoint (Cl 1 ∪ Cl 5 ∪ Cl 3) (Cl 7) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hdisj_Cl 1 7 (by omega), hdisj_Cl 5 7 (by omega)⟩, hdisj_Cl 3 7 (by omega)⟩
    have hcard_cov : #(Cl 1 ∪ Cl 5 ∪ Cl 3 ∪ Cl 7) = 5 := by rw [hcov, hO]
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at hcard_cov
    exact hcard_cov
  have hP0_card : #P0 = #(Cl 0)*(#(Cl 0)-1) + #(Cl 4)*(#(Cl 4)-1) + #(Cl 2)*(#(Cl 2)-1) + #(Cl 6)*(#(Cl 6)-1) +
      #(Cl 1)*(#(Cl 1)-1) + #(Cl 5)*(#(Cl 5)-1) + #(Cl 3)*(#(Cl 3)-1) + #(Cl 7)*(#(Cl 7)-1) := by
    have heq : P0 = (Finset.range 8).biUnion fun r => (Cl r).offDiag := by
      ext ⟨x, y⟩
      simp only [P0, Cl, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hx, hy, hne⟩, hm⟩
        refine ⟨x.val % 8, Nat.mod_lt _ (by omega), ⟨hx, rfl⟩, ⟨hy, ?_⟩, hne⟩
        have := hmod8_sub x y; omega
      · rintro ⟨r, hr, ⟨hx, hxr⟩, ⟨hy, hyr⟩, hne⟩
        refine ⟨⟨hx, hy, hne⟩, ?_⟩
        rw [hmod8_sub x y, hyr]; omega
    rw [heq, Finset.card_biUnion]
    · have hsum8 : (Finset.range 8 : Finset ℕ) = {0, 4, 2, 6, 1, 5, 3, 7} := by decide
      rw [hsum8]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.offDiag_card]
      have h1 : ∀ k : ℕ, k * k - k = k * (k - 1) := fun k => by
        cases k with | zero => simp | succ m => simp [Nat.mul_succ]
      simp only [h1]; ring
    · intro r1 _ r2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
      have := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      exact hne (by omega)
  have hP4_card : #P4 = 2 * (#(Cl 0) * #(Cl 4) + #(Cl 2) * #(Cl 6) + #(Cl 1) * #(Cl 5) + #(Cl 3) * #(Cl 7)) := by
    let B04 := (Cl 0 ×ˢ Cl 4) ∪ (Cl 4 ×ˢ Cl 0)
    let B26 := (Cl 2 ×ˢ Cl 6) ∪ (Cl 6 ×ˢ Cl 2)
    let B15 := (Cl 1 ×ˢ Cl 5) ∪ (Cl 5 ×ˢ Cl 1)
    let B37 := (Cl 3 ×ˢ Cl 7) ∪ (Cl 7 ×ˢ Cl 3)
    have hprod_dj : ∀ r1 c1 r2 c2, r1 ≠ r2 → Disjoint (Cl r1 ×ˢ Cl c1) (Cl r2 ×ˢ Cl c2) := by
      intro r1 c1 r2 c2 hne
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      exact hne ((Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2.symm.trans
        (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2)
    have hB04c : #B04 = 2 * (#(Cl 0) * #(Cl 4)) := by
      rw [Finset.card_union_of_disjoint (hprod_dj 0 4 4 0 (by omega)), Finset.card_product, Finset.card_product]; ring
    have hB26c : #B26 = 2 * (#(Cl 2) * #(Cl 6)) := by
      rw [Finset.card_union_of_disjoint (hprod_dj 2 6 6 2 (by omega)), Finset.card_product, Finset.card_product]; ring
    have hB15c : #B15 = 2 * (#(Cl 1) * #(Cl 5)) := by
      rw [Finset.card_union_of_disjoint (hprod_dj 1 5 5 1 (by omega)), Finset.card_product, Finset.card_product]; ring
    have hB37c : #B37 = 2 * (#(Cl 3) * #(Cl 7)) := by
      rw [Finset.card_union_of_disjoint (hprod_dj 3 7 7 3 (by omega)), Finset.card_product, Finset.card_product]; ring
    have hBdj1 : Disjoint B04 B26 := by
      simp only [B04, B26, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hprod_dj _ _ _ _ (by omega), hprod_dj _ _ _ _ (by omega)⟩,
        ⟨hprod_dj _ _ _ _ (by omega), hprod_dj _ _ _ _ (by omega)⟩⟩
    have hBdj2 : Disjoint B15 B37 := by
      simp only [B15, B37, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hprod_dj _ _ _ _ (by omega), hprod_dj _ _ _ _ (by omega)⟩,
        ⟨hprod_dj _ _ _ _ (by omega), hprod_dj _ _ _ _ (by omega)⟩⟩
    have hBdj3 : Disjoint (B04 ∪ B26) (B15 ∪ B37) := by
      simp only [B04, B26, B15, B37, Finset.disjoint_union_left, Finset.disjoint_union_right]
      refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
              ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩ <;> exact hprod_dj _ _ _ _ (by omega)
    have hmod4_8 : ∀ a b : ℕ, a < 8 → b < 8 → (a + 8 - b) % 8 = 4 →
        (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) ∨
        (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) := by
      have key : ∀ a b : Fin 8, (a.val + 8 - b.val) % 8 = 4 →
          (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 6) ∨
          (a.val = 6 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨
          (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) := by decide
      intro a b ha hb hm
      exact key ⟨a, ha⟩ ⟨b, hb⟩ hm
    have heq : P4 = (B04 ∪ B26) ∪ (B15 ∪ B37) := by
      ext ⟨x, y⟩
      simp only [P4, B04, B26, B15, B37, Cl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_offDiag, Finset.mem_product]
      have hsub := hmod8_sub x y
      constructor
      · rintro ⟨⟨hx, hy, _⟩, hm⟩
        have hm' : (x.val % 8 + 8 - y.val % 8) % 8 = 4 := by omega
        rcases hmod4_8 (x.val % 8) (y.val % 8) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hm' with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))
      · rintro (((⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩) | (⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)) |
          ((⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩) | (⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩))) <;>
          exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by omega⟩
    rw [heq, Finset.card_union_of_disjoint hBdj3, Finset.card_union_of_disjoint hBdj1,
      Finset.card_union_of_disjoint hBdj2, hB04c, hB26c, hB15c, hB37c]
    ring
  have hP2_card : #P2 = 2 * ((#(Cl 0) + #(Cl 4)) * (#(Cl 2) + #(Cl 6)) +
      (#(Cl 1) + #(Cl 5)) * (#(Cl 3) + #(Cl 7))) := by
    let E0 := Cl 0 ∪ Cl 4; let E2 := Cl 2 ∪ Cl 6
    let O1 := Cl 1 ∪ Cl 5; let O3 := Cl 3 ∪ Cl 7
    have hE0c : #E0 = #(Cl 0) + #(Cl 4) := Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro x h1 h2; have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
    have hE2c : #E2 = #(Cl 2) + #(Cl 6) := Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro x h1 h2; have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
    have hO1c : #O1 = #(Cl 1) + #(Cl 5) := Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro x h1 h2; have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
    have hO3c : #O3 = #(Cl 3) + #(Cl 7) := Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro x h1 h2; have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
    have hmem_m4 : ∀ x, (x ∈ E0 ↔ x ∈ A ∧ x.val % 4 = 0) ∧ (x ∈ E2 ↔ x ∈ A ∧ x.val % 4 = 2) ∧
        (x ∈ O1 ↔ x ∈ A ∧ x.val % 4 = 1) ∧ (x ∈ O3 ↔ x ∈ A ∧ x.val % 4 = 3) := by
      intro x; simp only [E0, E2, O1, O3, Cl, Finset.mem_union, Finset.mem_filter]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> try omega
      · rcases h with ⟨h, r⟩ | ⟨h, r⟩ <;> exact ⟨h, by omega⟩
      · rcases h with ⟨h, r⟩; have : x.val % 8 = 0 ∨ x.val % 8 = 4 := by omega
        rcases this with h0 | h4; exact Or.inl ⟨h, h0⟩; exact Or.inr ⟨h, h4⟩
      · rcases h with ⟨h, r⟩ | ⟨h, r⟩ <;> exact ⟨h, by omega⟩
      · rcases h with ⟨h, r⟩; have : x.val % 8 = 2 ∨ x.val % 8 = 6 := by omega
        rcases this with h2 | h6; exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨h, h6⟩
      · rcases h with ⟨h, r⟩ | ⟨h, r⟩ <;> exact ⟨h, by omega⟩
      · rcases h with ⟨h, r⟩; have : x.val % 8 = 1 ∨ x.val % 8 = 5 := by omega
        rcases this with h1 | h5; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h5⟩
      · rcases h with ⟨h, r⟩ | ⟨h, r⟩ <;> exact ⟨h, by omega⟩
      · rcases h with ⟨h, r⟩; have : x.val % 8 = 3 ∨ x.val % 8 = 7 := by omega
        rcases this with h3 | h7; exact Or.inl ⟨h, h3⟩; exact Or.inr ⟨h, h7⟩
    have heq : P2 = (E0 ×ˢ E2 ∪ E2 ×ˢ E0) ∪ (O1 ×ˢ O3 ∪ O3 ×ˢ O1) := by
      ext ⟨x, y⟩
      simp only [P2, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
        (hmem_m4 x).1, (hmem_m4 x).2.1, (hmem_m4 x).2.2.1, (hmem_m4 x).2.2.2,
        (hmem_m4 y).1, (hmem_m4 y).2.1, (hmem_m4 y).2.2.1, (hmem_m4 y).2.2.2]
      have hsub := hmod4_sub x y
      constructor
      · rintro ⟨⟨hx, hy, _⟩, hm⟩
        have : (x.val % 4 = 0 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 0) ∨
            (x.val % 4 = 1 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 1) := by omega
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
      · rintro ((⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩) | (⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)) <;>
          refine ⟨⟨hx, hy, fun h => by subst h; omega⟩, by omega⟩
    have hdj1 : Disjoint (E0 ×ˢ E2) (E2 ×ˢ E0) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have := ((hmem_m4 x).1.1 (Finset.mem_product.1 h1).1).2
      have := ((hmem_m4 x).2.1.1 (Finset.mem_product.1 h2).1).2; omega
    have hdj2 : Disjoint (O1 ×ˢ O3) (O3 ×ˢ O1) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have := ((hmem_m4 x).2.2.1.1 (Finset.mem_product.1 h1).1).2
      have := ((hmem_m4 x).2.2.2.1 (Finset.mem_product.1 h2).1).2; omega
    have hdj3 : Disjoint (E0 ×ˢ E2 ∪ E2 ×ˢ E0) (O1 ×ˢ O3 ∪ O3 ×ˢ O1) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have he : x.val % 2 = 0 := by
        rcases Finset.mem_union.1 h1 with h | h
        · have := ((hmem_m4 x).1.1 (Finset.mem_product.1 h).1).2; omega
        · have := ((hmem_m4 x).2.1.1 (Finset.mem_product.1 h).1).2; omega
      have ho : x.val % 2 = 1 := by
        rcases Finset.mem_union.1 h2 with h | h
        · have := ((hmem_m4 x).2.2.1.1 (Finset.mem_product.1 h).1).2; omega
        · have := ((hmem_m4 x).2.2.2.1 (Finset.mem_product.1 h).1).2; omega
      omega
    rw [heq, Finset.card_union_of_disjoint hdj3, Finset.card_union_of_disjoint hdj1,
      Finset.card_union_of_disjoint hdj2, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_product, hE0c, hE2c, hO1c, hO3c]
    ring
  have hPodd_card : #Podd = 20 := by
    let E := A.filter fun a => a.val % 2 = 0
    let O := A.filter fun a => a.val % 2 = 1
    have heq : Podd = E ×ˢ O ∪ O ×ˢ E := by
      ext ⟨x, y⟩
      simp only [Podd, E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      have hsub := val_sub_mod_two (by omega : 0 < 120) (by decide : 120 % 2 = 0) x y
      constructor
      · rintro ⟨⟨hx, hy, _⟩, hm⟩
        by_cases hx0 : x.val % 2 = 0
        · left; exact ⟨⟨hx, hx0⟩, ⟨hy, by omega⟩⟩
        · right; exact ⟨⟨hx, by omega⟩, ⟨hy, by omega⟩⟩
      · rintro (⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩) <;>
          refine ⟨⟨hx, hy, fun h => by subst h; omega⟩, by omega⟩
    have hdj : Disjoint (E ×ˢ O) (O ×ˢ E) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      have := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    rw [heq, Finset.card_union_of_disjoint hdj, Finset.card_product, Finset.card_product, hE, hO]
  exact ⟨hE_sum, hO_sum, hP0_card, hP4_card, hP2_card, hPodd_card⟩

private lemma q4_mod4_120 (x : ZMod 120) (h4 : 2 * (2 * x) = 0) (h2 : 2 * x ≠ 0) :
    x.val % 4 = 2 := by
  revert x h4 h2; decide +kernel

private lemma two_mul_eq_zero_120 (z : ZMod 120) (h : 2 * z = 0) :
    z = 0 ∨ z = 60 := by
  revert z h; decide +kernel

private lemma mul2_2to1_120 {A : Finset (ZMod 120)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 120)))
    (S : Finset (ZMod 120 × ZMod 120)) (T : Finset (ZMod 120))
    (hSA : S ⊆ A.offDiag) (hmaps : ∀ p ∈ S, 2 * (p.1 - p.2) ∈ T) :
    #S ≤ 2 * #T := by
  classical
  have hfib : ∀ d ∈ T, #(S.filter fun p => 2 * (p.1 - p.2) = d) ≤ 2 := by
    intro d _
    set F := S.filter fun p => 2 * (p.1 - p.2) = d
    rcases F.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]; simp
    · have hqd : 2 * (q.1 - q.2) = d := (Finset.mem_filter.1 hq).2
      have hsub : F.image (fun p => p.1 - p.2) ⊆ {q.1 - q.2, (q.1 - q.2) + 60} := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
        have hpd : 2 * (p.1 - p.2) = d := (Finset.mem_filter.1 hp).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases two_mul_eq_zero_120 ((p.1 - p.2) - (q.1 - q.2)) (by linear_combination hpd - hqd) with h | h
        · left; linear_combination h
        · right; linear_combination h
      have hinjF : Set.InjOn (fun p : ZMod 120 × ZMod 120 => p.1 - p.2) (F : Set (ZMod 120 × ZMod 120)) := by
        intro p hp p' hp' h
        obtain ⟨a1, a2, ha12⟩ := Finset.mem_offDiag.1 (hSA (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1)
        obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.1 (hSA (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).1)
        have := uniq_diff_of_inj hv hinj a1 a2 b1 b2 ha12 h
        exact Prod.ext this.1 this.2
      calc #F = #(F.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn hinjF).symm
        _ ≤ #({q.1 - q.2, (q.1 - q.2) + 60} : Finset (ZMod 120)) := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ d ∈ T, #(S.filter fun p => 2 * (p.1 - p.2) = d)
      ≤ ∑ _d ∈ T, 2 := Finset.sum_le_sum hfib
    _ = 2 * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma no_valid_120_e2_o5 {A : Finset (ZMod 120)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 120))) (hA : #A = 7)
    (hE : #(A.filter fun a => a.val % 2 = 0) = 2) (hO : #(A.filter fun a => a.val % 2 = 1) = 5) :
    False := by
  classical
  let L := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Q4 := A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0
  have hQ4_U : Q4 ⊆ U := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, h4⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
    refine Finset.mem_filter.2 ⟨hpO, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have hne : u ≠ v := fun h => by
      subst h; exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
    exact hne (mul_two_eq_of_inj hinj hu hv' (by linear_combination h4 - 2 * huv))
  have hQ4_le2 : #Q4 ≤ 2 := card_Q4_le_two (by omega) hv hinj
  have hUeven : Even #U := by
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩,
      fun h => hne (Prod.mk.inj h).1.symm⟩
    rintro ⟨u, hu, v, hv', heq⟩
    exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
  have hQ4even : Even #Q4 := by
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, h4⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩,
      by dsimp [Prod.swap]; linear_combination -h4⟩, fun h => hne (Prod.mk.inj h).1.symm⟩
  have hmast := master_ineq_card7 (by omega : 0 < 120) hv hinj hA
  have hU_eq_Q4 : U = Q4 := by
    symm
    apply Finset.eq_of_subset_of_card_le hQ4_U
    change 714 + 6 * #U ≤ 6 * 120 + 3 * #Q4 at hmast
    rcases hUeven with ⟨u, hu⟩
    rcases hQ4even with ⟨q, hq⟩
    have := Finset.card_le_card hQ4_U
    omega
  have hQ4_mod4 : ∀ p ∈ Q4, (p.1 - p.2).val % 4 = 2 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, h4⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    have h2ne : 2 * (p.1 - p.2) ≠ 0 := fun h =>
      hne (mul_two_eq_of_inj hinj h1 h2 (by linear_combination h))
    exact q4_mod4_120 (p.1 - p.2) h4 h2ne
  let Cl : ℕ → Finset (ZMod 120) := fun r => A.filter fun a => a.val % 8 = r
  let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 0
  let P4 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4
  let P2 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 2
  let Podd := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  obtain ⟨hE_sum, hO_sum, hP0_card, hP4_card, hP2_card, hPodd_card⟩ := mod8_counts_120 A hE hO
  change #(Cl 0) + #(Cl 4) + #(Cl 2) + #(Cl 6) = 2 at hE_sum
  change #(Cl 1) + #(Cl 5) + #(Cl 3) + #(Cl 7) = 5 at hO_sum
  change #P0 = #(Cl 0) * (#(Cl 0) - 1) + #(Cl 4) * (#(Cl 4) - 1) + #(Cl 2) * (#(Cl 2) - 1) +
         #(Cl 6) * (#(Cl 6) - 1) + #(Cl 1) * (#(Cl 1) - 1) + #(Cl 5) * (#(Cl 5) - 1) +
         #(Cl 3) * (#(Cl 3) - 1) + #(Cl 7) * (#(Cl 7) - 1) at hP0_card
  change #P4 = 2 * (#(Cl 0) * #(Cl 4) + #(Cl 2) * #(Cl 6) + #(Cl 1) * #(Cl 5) + #(Cl 3) * #(Cl 7)) at hP4_card
  change #P2 = 2 * ((#(Cl 0) + #(Cl 4)) * (#(Cl 2) + #(Cl 6)) +
         (#(Cl 1) + #(Cl 5)) * (#(Cl 3) + #(Cl 7))) at hP2_card
  change #Podd = 20 at hPodd_card
  have hmod8_sub := mod8_sub_120
  have hmul2_m8 := mul2_m8_120
  have hmul2_inj_m8 := mul2_inj_m8_120
  -- Every pair in P0, P4, Podd, and P2 \ Q4 is in L!
  have hmemL_of_notQ4 : ∀ p ∈ A.offDiag, p ∉ Q4 → p ∈ L := by
    intro p hp hnot
    by_contra hnotL
    have hpU : p ∈ U := Finset.mem_filter.2 ⟨hp, fun h => hnotL (Finset.mem_filter.2 ⟨hp, h⟩)⟩
    rw [hU_eq_Q4] at hpU; exact hnot hpU
  have hmul2_2to1 := mul2_2to1_120 hv hinj
  -- 1) #P4 ≤ #P0 (via x ↦ 2 * x injective on P4 into P0.image diff)
  have hP4_le_P0 : #P4 ≤ #P0 := by
    have hmaps : ∀ p ∈ P4, 2 * (p.1 - p.2) ∈ P0.image fun q => q.1 - q.2 := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpO, hm4⟩
      have hnotQ : p ∉ Q4 := fun hq => by have := hQ4_mod4 p hq; omega
      rcases Finset.mem_filter.1 (hmemL_of_notQ4 p hpO hnotQ) with ⟨_, u, hu, v, hv', huv⟩
      have hne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
        exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
      refine Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', hne⟩, ?_⟩, huv.symm⟩
      rw [← huv]; exact (hmul2_m8 _).2.1 hm4
    have hinj4 : Set.InjOn (fun p : ZMod 120 × ZMod 120 => 2 * (p.1 - p.2)) (P4 : Set (ZMod 120 × ZMod 120)) := by
      intro p hp q hq heq
      have hp4 := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      have hq4 := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hdiff := hmul2_inj_m8 _ _ (by rw [hp4.2, hq4.2]) heq
      obtain ⟨a1, a2, ha12⟩ := Finset.mem_offDiag.1 hp4.1
      obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.1 hq4.1
      have := uniq_diff_of_inj hv hinj a1 a2 b1 b2 ha12 hdiff
      exact Prod.ext this.1 this.2
    calc #P4 = #(P4.image fun p => 2 * (p.1 - p.2)) := (Finset.card_image_of_injOn hinj4).symm
      _ ≤ #(P0.image fun q => q.1 - q.2) := Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
      _ ≤ #P0 := Finset.card_image_le
  -- 2) #P2 ≤ 2 * #P4 + 2 (via P2 \ Q4 mapping 2-to-1 into P4.image diff)
  have hP2_le : #P2 ≤ 2 * #P4 + 2 := by
    let S2 := P2 \ Q4
    let T4 := P4.image fun q => q.1 - q.2
    have hmaps : ∀ p ∈ S2, 2 * (p.1 - p.2) ∈ T4 := by
      intro p hp
      rcases Finset.mem_sdiff.1 hp with ⟨hp2, hnotQ⟩
      rcases Finset.mem_filter.1 hp2 with ⟨hpO, hm2⟩
      rcases Finset.mem_filter.1 (hmemL_of_notQ4 p hpO hnotQ) with ⟨_, u, hu, v, hv', huv⟩
      have hne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
        exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
      refine Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', hne⟩, ?_⟩, huv.symm⟩
      rw [← huv]; exact (hmul2_m8 _).2.2.1 hm2
    have hsubA : S2 ⊆ A.offDiag := fun p hp => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1
    have h1 : #S2 ≤ 2 * #T4 := mul2_2to1_120 hv hinj S2 T4 hsubA hmaps
    have h2 : #T4 ≤ #P4 := Finset.card_image_le
    have h3 : #P2 ≤ #S2 + #Q4 := by
      have hsub : P2 ⊆ S2 ∪ Q4 := fun x hx => by
        by_cases h : x ∈ Q4; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  -- 3) 10 ≤ #P2 (via Podd mapping 2-to-1 into P2.image diff)
  have h10_le_P2 : 10 ≤ #P2 := by
    let T2 := P2.image fun q => q.1 - q.2
    have hmaps : ∀ p ∈ Podd, 2 * (p.1 - p.2) ∈ T2 := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpO, hm1⟩
      have hnotQ : p ∉ Q4 := fun hq => by have := hQ4_mod4 p hq; omega
      rcases Finset.mem_filter.1 (hmemL_of_notQ4 p hpO hnotQ) with ⟨_, u, hu, v, hv', huv⟩
      have hne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
        exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
      refine Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', hne⟩, ?_⟩, huv.symm⟩
      rw [← huv]; exact (hmul2_m8 _).2.2.2 hm1
    have hsubA : Podd ⊆ A.offDiag := fun p hp => (Finset.mem_filter.1 hp).1
    have h1 : #Podd ≤ 2 * #T2 := mul2_2to1_120 hv hinj Podd T2 hsubA hmaps
    have h2 : #T2 ≤ #P2 := Finset.card_image_le
    rw [hPodd_card] at h1; omega
  -- Apply checkMod8Splits120 to get #P0 = 6 and a mod-8 class T of size 3!
  have hsplit_res : #P0 = 6 ∧ (#(Cl 1) = 3 ∨ #(Cl 5) = 3 ∨ #(Cl 3) = 3 ∨ #(Cl 7) = 3) := by
    have hchk := checkMod8Splits120_true
    simp only [checkMod8Splits120, List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk #(Cl 0) (by omega) #(Cl 4) (by omega) #(Cl 2) (by omega) #(Cl 6) (by omega)
    simp only [hE_sum, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      List.mem_range] at hspec
    have hspec2 := hspec #(Cl 1) (by omega) #(Cl 5) (by omega) #(Cl 3) (by omega) #(Cl 7) (by omega)
    simp only [hO_sum, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hspec2
    rw [← hP0_card, ← hP4_card, ← hP2_card] at hspec2
    have hcond : (decide (#P4 ≤ #P0) && decide (#P2 ≤ 2 * #P4 + 2) && decide (10 ≤ #P2)) = true := by
      simp [hP4_le_P0, hP2_le, h10_le_P2]
    rw [if_pos hcond] at hspec2
    simpa [Bool.and_eq_true, Bool.or_eq_true, or_assoc] using hspec2
  obtain ⟨r, hr3⟩ : ∃ r, #(Cl r) = 3 := by
    rcases hsplit_res.2 with h | h | h | h
    · exact ⟨1, h⟩
    · exact ⟨5, h⟩
    · exact ⟨3, h⟩
    · exact ⟨7, h⟩
  let T := Cl r
  have hT_off_sub : T.offDiag ⊆ P0 := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨h1, h2, hne⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne⟩, ?_⟩
    rw [hmod8_sub]
    have h1r := (Finset.mem_filter.1 h1).2
    have h2r := (Finset.mem_filter.1 h2).2
    omega
  have hT_off_eq : T.offDiag = P0 :=
    Finset.eq_of_subset_of_card_le hT_off_sub (by rw [Finset.offDiag_card, hr3, hsplit_res.1])
  -- Extract the 3 elements x0, x1, x2 of T
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by change 0 < #(Cl r); omega : 0 < #T)
  have hT2 : #(T.erase x0) = 2 := by rw [Finset.card_erase_of_mem hx0, hr3]
  obtain ⟨x1, hx1'⟩ := Finset.card_pos.1 (by omega : 0 < #(T.erase x0))
  obtain ⟨x2, hx21, hT2eq⟩ := pair_eq_of_mem_of_card_two hT2 hx1'
  have hx10 : x1 ≠ x0 := (Finset.mem_erase.1 hx1').1
  have hx20 : x2 ≠ x0 := (Finset.mem_erase.1 (by rw [hT2eq]; simp)).1
  have hx1 : x1 ∈ T := (Finset.mem_erase.1 hx1').2
  have hx2 : x2 ∈ T := (Finset.mem_erase.1 (by rw [hT2eq]; simp)).2
  have hTeq : T = {x0, x1, x2} := by rw [← hT2eq, Finset.insert_erase hx0]
  have hx0A : x0 ∈ A := (Finset.mem_filter.1 hx0).1
  have hx1A : x1 ∈ A := (Finset.mem_filter.1 hx1).1
  have hx2A : x2 ∈ A := (Finset.mem_filter.1 hx2).1
  let a := x1 - x0
  let b := x2 - x0
  have ha8 : a.val % 8 = 0 := (Finset.mem_filter.1 (@hT_off_sub (x1, x0) (Finset.mem_offDiag.2 ⟨hx1, hx0, hx10⟩))).2
  have hb8 : b.val % 8 = 0 := (Finset.mem_filter.1 (@hT_off_sub (x2, x0) (Finset.mem_offDiag.2 ⟨hx2, hx0, hx20⟩))).2
  have hD_eq : P0.image (fun p => p.1 - p.2) = {a, b, b - a, -a, -b, a - b} := by
    rw [← hT_off_eq]
    ext z
    simp only [Finset.mem_image, Finset.mem_offDiag, hTeq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv', huv⟩, rfl⟩
      dsimp only at hu hv' huv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals dsimp only [a, b]
      · right; right; right; left; ring
      · right; right; right; right; left; ring
      · left; rfl
      · right; right; right; right; right; ring
      · right; left; rfl
      · right; right; left; ring
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨(x1, x0), ⟨Or.inr (Or.inl rfl), Or.inl rfl, hx10⟩, rfl⟩
      · exact ⟨(x2, x0), ⟨Or.inr (Or.inr rfl), Or.inl rfl, hx20⟩, rfl⟩
      · exact ⟨(x2, x1), ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hx21⟩, by simp [a, b]⟩
      · exact ⟨(x0, x1), ⟨Or.inl rfl, Or.inr (Or.inl rfl), hx10.symm⟩, by simp [a]⟩
      · exact ⟨(x0, x2), ⟨Or.inl rfl, Or.inr (Or.inr rfl), hx20.symm⟩, by simp [b]⟩
      · exact ⟨(x1, x2), ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hx21.symm⟩, by simp [a, b]⟩
  have hclosed : ∀ p ∈ P0, 2 * (p.1 - p.2) ∈ P0.image fun q => q.1 - q.2 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hm0⟩
    have hnotQ : p ∉ Q4 := fun hq => by have := hQ4_mod4 p hq; omega
    rcases Finset.mem_filter.1 (hmemL_of_notQ4 p hpO hnotQ) with ⟨_, u, hu, v, hv', huv⟩
    have hne : u ≠ v := fun h => by
      subst h; rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
      exact h12 (mul_two_eq_of_inj hinj h1 h2 (by linear_combination huv))
    refine Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', hne⟩, ?_⟩, huv.symm⟩
    rw [← huv]; exact (hmul2_m8 _).1 hm0
  have h2a : 2 * a ∈ ({a, b, b - a, -a, -b, a - b} : Finset (ZMod 120)) := by
    rw [← hD_eq]; exact hclosed (x1, x0) (hT_off_sub (Finset.mem_offDiag.2 ⟨hx1, hx0, hx10⟩))
  have h2b : 2 * b ∈ ({a, b, b - a, -a, -b, a - b} : Finset (ZMod 120)) := by
    rw [← hD_eq]; exact hclosed (x2, x0) (hT_off_sub (Finset.mem_offDiag.2 ⟨hx2, hx0, hx20⟩))
  have h2ba : 2 * (b - a) ∈ ({a, b, b - a, -a, -b, a - b} : Finset (ZMod 120)) := by
    rw [← hD_eq, show b - a = x2 - x1 by simp [a, b]]
    exact hclosed (x2, x1) (hT_off_sub (Finset.mem_offDiag.2 ⟨hx2, hx1, hx21⟩))
  have hneq_pair : ∀ u1 v1 u2 v2, u1 ∈ A → v1 ∈ A → u2 ∈ A → v2 ∈ A → u1 ≠ v1 →
      (u1 ≠ u2 ∨ v1 ≠ v2) → u1 - v1 ≠ u2 - v2 := fun u1 v1 u2 v2 hu1 hv1 hu2 hv2 hne hdis h => by
    have := uniq_diff_of_inj hv hinj hu1 hv1 hu2 hv2 hne h
    rcases hdis with h1 | h2; exact h1 this.1; exact h2 this.2
  exact no_closed_3set_mod120 a b ha8 hb8
    (sub_ne_zero.2 hx10) (sub_ne_zero.2 hx20) (fun h => hx21 (by linear_combination -h))
    (by change x1 - x0 ≠ -(x1 - x0); rw [neg_sub]; exact hneq_pair x1 x0 x0 x1 hx1A hx0A hx0A hx1A hx10 (Or.inl hx10))
    (by change x2 - x0 ≠ -(x2 - x0); rw [neg_sub]; exact hneq_pair x2 x0 x0 x2 hx2A hx0A hx0A hx2A hx20 (Or.inl hx20))
    (by rw [show b - a = x2 - x1 by simp [a, b], neg_sub]; exact hneq_pair x2 x1 x1 x2 hx2A hx1A hx1A hx2A hx21 (Or.inl hx21))
    (by rw [show b - a = x2 - x1 by simp [a, b]]; exact hneq_pair x1 x0 x2 x1 hx1A hx0A hx2A hx1A hx10 (Or.inl hx21.symm))
    (by rw [show a - b = x1 - x2 by simp [a, b]]; exact hneq_pair x1 x0 x1 x2 hx1A hx0A hx1A hx2A hx10 (Or.inr hx20.symm))
    (by rw [show b - a = x2 - x1 by simp [a, b]]; exact hneq_pair x2 x0 x2 x1 hx2A hx0A hx2A hx1A hx20 (Or.inr hx10.symm))
    (by rw [show a - b = x1 - x2 by simp [a, b]]; exact hneq_pair x2 x0 x1 x2 hx2A hx0A hx1A hx2A hx20 (Or.inl hx21))
    (by change x1 - x0 ≠ -(x2 - x0); rw [neg_sub]; exact hneq_pair x1 x0 x0 x2 hx1A hx0A hx0A hx2A hx10 (Or.inl hx10))
    ⟨h2a, h2b, h2ba⟩

private lemma parity_card_sum {N : ℕ} (A : Finset (ZMod N)) :
    #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = #A := by
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod N => a.val % 2 = 0)
  have heq : (A.filter fun a : ZMod N => ¬ (a.val % 2 = 0)) = A.filter fun a => a.val % 2 = 1 := by
    ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [heq] at h; exact h

private lemma shift_one_swaps_parity {N : ℕ} (hN : 0 < N) (hev : N % 2 = 0) (A : Finset (ZMod N)) :
    #((A.image fun x => x + 1).filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 1) ∧
    #((A.image fun x => x + 1).filter fun a => a.val % 2 = 1) = #(A.filter fun a => a.val % 2 = 0) := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  have hval : ∀ x : ZMod N, (x + 1).val % 2 = (x.val + 1) % 2 := by
    intro x
    have h1 : (x + 1).val = (x.val + 1) % N := by
      rw [← ZMod.val_natCast]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [h1, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hev)]
  have hinj : Function.Injective (fun x : ZMod N => x + 1) := add_left_injective 1
  constructor
  · have heq : ((A.image fun x => x + 1).filter fun a => a.val % 2 = 0) =
        (A.filter fun a => a.val % 2 = 1).image fun x => x + 1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h0⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩; have := hval x; omega
      · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩; have := hval x; omega
    rw [heq, Finset.card_image_of_injective _ hinj]
  · have heq : ((A.image fun x => x + 1).filter fun a => a.val % 2 = 1) =
        (A.filter fun a => a.val % 2 = 0).image fun x => x + 1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h1⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩; have := hval x; omega
      · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩; have := hval x; omega
    rw [heq, Finset.card_image_of_injective _ hinj]

end ParityAndEndgame

end OMA.P_Arxiv_2607_08366_H1

open Finset in
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H1 := by
  classical
  intro N h92 h124 hev A hA hinj hE hO hv
  have hN : 0 < N := by omega
  have hmast := OMA.P_Arxiv_2607_08366_H1.master_ineq_card7 hN hv hinj hA
  set U := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  set Q4 := A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0
  have hQ4_U : Q4 ⊆ U := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, h4⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, h12⟩
    refine Finset.mem_filter.2 ⟨hpO, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have hne : u ≠ v := fun h => by
      subst h; exact h12 (hinj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) (by linear_combination huv))
    exact hne (hinj (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv') (by linear_combination h4 - 2 * huv))
  have hQ4_le_U : #Q4 ≤ #U := Finset.card_le_card hQ4_U
  have hQ4_le2 : #Q4 ≤ 2 := OMA.P_Arxiv_2607_08366_H1.card_Q4_le_two hN hv hinj
  -- 714 <= 6 * N unconditionally, so N = 120 or N = 122!
  have hN_cases : N = 120 ∨ N = 122 := by omega
  -- Parity counts: #E + #O = 7, both >= 2
  have hEO := OMA.P_Arxiv_2607_08366_H1.parity_card_sum A
  rw [hA] at hEO
  have hL_bound := OMA.P_Arxiv_2607_08366_H1.card_L_le_two_mul_same_parity hN hev hv hinj
  have hLU : #(A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) + #U = 42 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change _ + #U = #A.offDiag at h1
    rw [Finset.offDiag_card, hA] at h1; omega
  -- Exclude {#E, #O} = {3, 4} (forces #U >= 6 => 714 + 36 <= 6*N + 6 => 124 <= N)
  have hbal_cases : (#(A.filter fun a => a.val % 2 = 0) = 2 ∧ #(A.filter fun a => a.val % 2 = 1) = 5) ∨
      (#(A.filter fun a => a.val % 2 = 0) = 5 ∧ #(A.filter fun a => a.val % 2 = 1) = 2) := by
    have h34 : ¬ (#(A.filter fun a => a.val % 2 = 0) = 3 ∧ #(A.filter fun a => a.val % 2 = 1) = 4) := by
      rintro ⟨h3, h4⟩; rw [h3, h4] at hL_bound; omega
    have h43 : ¬ (#(A.filter fun a => a.val % 2 = 0) = 4 ∧ #(A.filter fun a => a.val % 2 = 1) = 3) := by
      rintro ⟨h4, h3⟩; rw [h4, h3] at hL_bound; omega
    omega
  -- Reduce to #E = 2, #O = 5 by translating by 1 if needed
  have hex_25 : ∃ B : Finset (ZMod N), #B = 7 ∧ Set.InjOn (fun x => 2 * x) (B : Set (ZMod N)) ∧
      #(B.filter fun a => a.val % 2 = 0) = 2 ∧ #(B.filter fun a => a.val % 2 = 1) = 5 ∧
      Arxiv.«2607.08366».IsValidMod B := by
    rcases hbal_cases with ⟨h2, h5⟩ | ⟨h5, h2⟩
    · exact ⟨A, hA, hinj, h2, h5, hv⟩
    · let B := A.image fun x => x + 1
      have hsw := OMA.P_Arxiv_2607_08366_H1.shift_one_swaps_parity hN hev A
      refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective A (add_left_injective 1), hA]
      · intro x hx y hy hxy
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
        have hab : a = b := hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (by linear_combination hxy)
        rw [hab]
      · rw [hsw.1, h2]
      · rw [hsw.2, h5]
      · have hBeq : B = A.image fun a => a - (-1) := by
          ext x; simp only [B, Finset.mem_image, sub_neg_eq_add]
        rw [hBeq]
        exact OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A (-1) hv
  obtain ⟨B, hB, hBinj, hBE, hBO, hBv⟩ := hex_25
  rcases hN_cases with rfl | rfl
  · exact OMA.P_Arxiv_2607_08366_H1.no_valid_120_e2_o5 hBv hBinj hB hBE hBO
  · exact OMA.P_Arxiv_2607_08366_H1.no_valid_122_e2_o5 hBv hBinj hB hBE hBO

