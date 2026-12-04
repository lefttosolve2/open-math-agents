import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

-- Step Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1.H2:
--   hypothesis H2 of reduction Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1
-- Credit: @walterreade

/-!
# Proof of `H2` (balanced even moduli `184 ≤ N < 248`, `|A| = 8`)

We prove that for every even `N` with `184 ≤ N < 248` and every `8`-element subset
`A ⊆ ZMod N` on which multiplication by `2` is injective and both parity classes have size at
least `2`, `A` cannot be `IsValidMod A`.

Overview:
1. A Dawson–Sankoff 4-sum bound adapted to `|A| = 8` with `Set.InjOn (2 * ·) A`, combined with
   complement duality `4 + 4 = 8` (`2 * #(4A) ≤ N + 70`), yields the master inequality
   `714 + 4 * #U_ord + #Dead_ord ≤ 3 * N + 3 * #Q4` where `Q4 ⊆ U_ord` is the set of order-4
   difference pairs (`#Q4 ≤ 2`). This excludes every even `N ≤ 236`, leaving `N ∈ {238, 240, 242, 244, 246}`.
2. After translating by `1` if needed so `e = #E ≤ #O = o` (`e ∈ {2, 3, 4}`):
   - `N = 238`: `#Q4 = #U_ord = 0` forces `e = 2, o = 6` and a `2`-closed symmetric 32-set in
     `ZMod 119 \ {0}`, impossible since unit orbit-pairs have size `48 > 32` and non-units number `22 < 32`.
   - `N = 240`: `U_ord = Q4` and mod-16 counting kills `e ∈ {3, 4}` and splits `e = 2, o = 6` into
     `d0 = 6` (a 3-set in `16 * ZMod 15` with diffs in `{3,6,9,12,5,10}`, impossible) or
     `(d0, d8) = (4, 4)` (`24, 48, 72, 96 ∈ D`, killed by two 3-element sum identities).
   - `N = 242`: `#Q4 = 0, #U_ord ≤ 2` forces `e = 2, o = 6` and `S ⊆ ZMod 121 \ {0}` to be
     (up to unit scaling) an arc of 16 pairs or an arc of 11 pairs plus `11ℤ`, neither containing a Sidon 6-set.
   - `N = 244`: mod-4 counting + `Dead_ord` leaves only `(1,1|1,5)` (Sidon 5-set in `ZMod 61` 10-arc or
     9-arc + isolated pair) and `(0,2|2,4)` (Sidon 4-set in `ZMod 61` 8-arc), all empty.
   - `N = 246`: `#Q4 = 0, 4 * #U_ord + #Dead_ord ≤ 24` kills `e ∈ {3, 4}` directly, and for `e = 2, o = 6`
     reduces `#U_even ∈ {2, 4}` via mod-3 pigeonhole and unit scaling to four explicit supersets
     in `ZMod 123 \ {0}` with no Sidon 5-set or 6-set.
-/

namespace OMA.P_Arxiv_2607_08366_H2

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

section PairClique8

private def mask2Pairs8 : List (Nat × Nat) :=
  let masks := (List.range 8).flatMap fun i =>
    (List.range 8).filterMap fun j =>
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
  let ws := (List.range 8).map fun i => vecAt a i + vecAt b i - vecAt c i - vecAt d i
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

private def checkNo4Clique8 : Bool :=
  clqLoop1 (mask2Pairs8.filter fun u => compatMask (3, 12) u)

private theorem checkNo4Clique8_true : checkNo4Clique8 = true := by
  decide +kernel

private lemma mem_mask2Pairs8 {p q : Nat} (hp : p < 256) (hq : q < 256)
    (hcP : ((List.range 8).filter fun i => p.testBit i).length = 2)
    (hcQ : ((List.range 8).filter fun i => q.testBit i).length = 2)
    (hdj : (p &&& q) = 0) : (p, q) ∈ mask2Pairs8 := by
  have key : ∀ p : Nat, p < 256 →
      ((List.range 8).filter fun i => p.testBit i).length = 2 →
      p ∈ (List.range 8).flatMap fun i =>
        (List.range 8).filterMap fun j =>
          if i < j then some ((1 <<< i) ||| (1 <<< j)) else none := by
    decide +kernel
  have hp' := key p hp hcP
  have hq' := key q hq hcQ
  rw [mask2Pairs8, List.mem_flatMap]
  refine ⟨p, hp', ?_⟩
  rw [List.mem_filterMap]
  exact ⟨q, hq', by simp [hdj]⟩

private lemma checkNo4Clique8_sound {u v w : Nat × Nat}
    (hu : u ∈ mask2Pairs8) (hv : v ∈ mask2Pairs8) (hw : w ∈ mask2Pairs8)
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
  exact hloop1 _ checkNo4Clique8_true u v w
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

private def finsetToMask8 (S : Finset (Fin 8)) : Nat :=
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

private lemma testBit_finsetToMask8 (S : Finset (Fin 8)) (k : Nat) :
    (finsetToMask8 S).testBit k = decide (∃ i ∈ S, i.val = k) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [finsetToMask8]
  | insert a s ha ih =>
    rw [finsetToMask8, Finset.sum_insert ha]
    change ((1 <<< a.val) + finsetToMask8 s).testBit k = _
    have hdisj : ((1 <<< a.val) &&& finsetToMask8 s) = 0 := by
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

private lemma finsetToMask8_lt (S : Finset (Fin 8)) : finsetToMask8 S < 256 := by
  have h1 : finsetToMask8 S ≤ ∑ i : Fin 8, (1 <<< i.val) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 : (∑ i : Fin 8, (1 <<< i.val)) = 255 := by decide
  omega

private lemma finsetToMask8_inj : Function.Injective finsetToMask8 := by
  intro S T h
  ext i
  have hb := congrArg (fun n => n.testBit i.val) h
  rw [testBit_finsetToMask8, testBit_finsetToMask8] at hb
  have hS : (∃ j ∈ S, j.val = i.val) ↔ i ∈ S :=
    ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hT : (∃ j ∈ T, j.val = i.val) ↔ i ∈ T :=
    ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  simpa [hS, hT] using hb

private lemma finsetToMask8_and_eq_zero (S T : Finset (Fin 8)) :
    (finsetToMask8 S &&& finsetToMask8 T) = 0 ↔ Disjoint S T := by
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have hb := congrArg (fun n => n.testBit i.val) h
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_finsetToMask8, testBit_finsetToMask8] at hb
    have h1 : ∃ j ∈ S, j.val = i.val := ⟨i, hiS, rfl⟩
    have h2 : ∃ j ∈ T, j.val = i.val := ⟨i, hiT, rfl⟩
    simp [h1, h2] at hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_finsetToMask8, testBit_finsetToMask8]
    by_cases h1 : ∃ i ∈ S, i.val = k
    · rcases h1 with ⟨i, hiS, rfl⟩
      have h2 : ¬ ∃ j ∈ T, j.val = i.val := by
        rintro ⟨j, hjT, hj⟩
        exact Finset.disjoint_left.1 h hiS ((Fin.ext hj) ▸ hjT)
      simp [h2]
    · simp [h1]

private lemma finsetToMask8_filter_len (S : Finset (Fin 8)) :
    ((List.range 8).filter fun i => (finsetToMask8 S).testBit i).length = #S := by
  have h1 : ((List.range 8).filter fun i => (finsetToMask8 S).testBit i).length =
      ((List.finRange 8).filter fun i : Fin 8 => decide (i ∈ S)).length := by
    have hmap : List.range 8 = (List.finRange 8).map Fin.val := by decide
    rw [hmap, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    rw [Function.comp_apply, testBit_finsetToMask8]
    have : (∃ j ∈ S, j.val = i.val) ↔ i ∈ S :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp [this]
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin 8 => i ∈ S).card = #S := by simp
  rw [← h2]
  have hu : (Finset.univ : Finset (Fin 8)).val = ↑(List.finRange 8) := rfl
  simp [Finset.card, Finset.filter, hu]

private lemma no_combo_kills_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (f : Fin 8 → ZMod N) (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ A)
    {d : ZMod N}
    {P0 Q0 P1 Q1 P2 Q2 P3 Q3 : Finset (Fin 8)}
    (hs0 : (∑ i ∈ Q0, f i) - (∑ i ∈ P0, f i) = d)
    (hs1 : (∑ i ∈ Q1, f i) - (∑ i ∈ P1, f i) = d)
    (hs2 : (∑ i ∈ Q2, f i) - (∑ i ∈ P2, f i) = d)
    (hs3 : (∑ i ∈ Q3, f i) - (∑ i ∈ P3, f i) = d)
    (hc0 : #P0 = #Q0) (hc1 : #P1 = #Q1) (hc2 : #P2 = #Q2) (hc3 : #P3 = #Q3)
    (hk : comboKills (finsetToMask8 P0, finsetToMask8 Q0) (finsetToMask8 P1, finsetToMask8 Q1)
      (finsetToMask8 P2, finsetToMask8 Q2) (finsetToMask8 P3, finsetToMask8 Q3) = true) : False := by
  classical
  let m : Fin 4 → Nat × Nat := ![
    (finsetToMask8 P0, finsetToMask8 Q0),
    (finsetToMask8 P1, finsetToMask8 Q1),
    (finsetToMask8 P2, finsetToMask8 Q2),
    (finsetToMask8 P3, finsetToMask8 Q3)]
  let w : Fin 8 → ℤ := fun i =>
    vecAt (m 0) i.val + vecAt (m 1) i.val - vecAt (m 2) i.val - vecAt (m 3) i.val
  have hvec : ∀ (P Q : Finset (Fin 8)) (i : Fin 8),
      vecAt (finsetToMask8 P, finsetToMask8 Q) i.val =
        (if i ∈ Q then (1 : ℤ) else 0) - (if i ∈ P then 1 else 0) := by
    intro P Q i
    simp only [vecAt, testBit_finsetToMask8]
    have hP : (∃ j ∈ P, j.val = i.val) ↔ i ∈ P :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hQ : (∃ j ∈ Q, j.val = i.val) ↔ i ∈ Q :=
      ⟨fun ⟨j, hj, hv⟩ => (Fin.ext hv) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp [hP, hQ]
  have hw_sum0 : ∑ i : Fin 8, w i = 0 := by
    have hsub : ∀ (P Q : Finset (Fin 8)), #P = #Q →
        ∑ i : Fin 8, vecAt (finsetToMask8 P, finsetToMask8 Q) i.val = 0 := by
      intro P Q hPQ
      simp_rw [hvec P Q]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin 8, if i ∈ Q then (1 : ℤ) else 0) = (#Q : ℤ) := by simp
      have h2 : (∑ i : Fin 8, if i ∈ P then (1 : ℤ) else 0) = (#P : ℤ) := by simp
      omega
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, m, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hsub P0 Q0 hc0, hsub P1 Q1 hc1, hsub P2 Q2 hc2, hsub P3 Q3 hc3]
    omega
  have hw_zmod0 : ∑ i : Fin 8, (w i : ZMod N) * f i = 0 := by
    have hsub : ∀ (P Q : Finset (Fin 8)),
        ∑ i : Fin 8, ((vecAt (finsetToMask8 P, finsetToMask8 Q) i.val : ℤ) : ZMod N) * f i =
          (∑ i ∈ Q, f i) - (∑ i ∈ P, f i) := by
      intro P Q
      simp_rw [hvec P Q]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      · simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
    have hsplit : ∀ i : Fin 8, (w i : ZMod N) * f i =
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
  obtain ⟨⟨_, ⟨k, hk8, rfl⟩, hwk⟩, hbd⟩ := hk
  have hne : ∃ i : Fin 8, w i ≠ 0 := ⟨⟨k, hk8⟩, hwk⟩
  have hkill : ∀ (v : Fin 8 → ℤ), (∑ i : Fin 8, v i = 0) →
      (∑ i : Fin 8, (v i : ZMod N) * f i = 0) → (∃ i, v i ≠ 0) → (∀ i, v i ≤ 1) → False := by
    intro v hv0 hvz hvne hvle
    let Q : Finset (ZMod N) := (Finset.univ.filter fun i : Fin 8 => v i = 1).image f
    let P : Multiset (ZMod N) :=
      ∑ i : Fin 8, Multiset.replicate (Int.toNat (-v i)) (f i)
    have hQsub : Q ⊆ A := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hf_mem i
    have hPsub : ∀ x ∈ P, x ∈ A := by
      have hmem_sum : ∀ (s : Finset (Fin 8)) (g : Fin 8 → Multiset (ZMod N)) (x : ZMod N),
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
    have hpos_neg : ∀ i : Fin 8,
        (if v i = 1 then (1 : ℤ) else 0) - (Int.toNat (-v i) : ℤ) = v i := by
      intro i; have := hvle i; split_ifs <;> omega
    have hcard : P.card = #Q := by
      have hPc : P.card = ∑ i : Fin 8, Int.toNat (-v i) := by
        simp [P, map_sum, Multiset.card_replicate]
      have hQc : #Q = #(Finset.univ.filter fun i : Fin 8 => v i = 1) :=
        Finset.card_image_of_injective _ hf_inj
      have hsum_z : (∑ i : Fin 8, if v i = 1 then (1 : ℤ) else 0) -
          (∑ i : Fin 8, (Int.toNat (-v i) : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_congr rfl fun i _ => hpos_neg i).trans hv0
      have hq_z : (∑ i : Fin 8, if v i = 1 then (1 : ℤ) else 0) = (#Q : ℤ) := by
        rw [hQc]; simp
      have hp_z : (∑ i : Fin 8, (Int.toNat (-v i) : ℤ)) = (P.card : ℤ) := by
        rw [hPc]; push_cast; rfl
      omega
    have hsum : P.sum = ∑ x ∈ Q, x := by
      have hPs : P.sum = ∑ i : Fin 8, ((Int.toNat (-v i) : ℕ) : ZMod N) * f i := by
        have hsum_ms : ∀ (s : Finset (Fin 8)) (g : Fin 8 → Multiset (ZMod N)),
            (∑ i ∈ s, g i).sum = ∑ i ∈ s, (g i).sum := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]
        rw [show P.sum = ∑ i : Fin 8, (Multiset.replicate (Int.toNat (-v i)) (f i)).sum from
          hsum_ms Finset.univ _]
        simp [Multiset.sum_replicate, nsmul_eq_mul]
      have hQs : ∑ x ∈ Q, x = ∑ i : Fin 8, (if v i = 1 then (1 : ZMod N) else 0) * f i := by
        rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
        simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      have hdiff : (∑ x ∈ Q, x) - P.sum = ∑ i : Fin 8, (v i : ZMod N) * f i := by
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
      rw [show P.count (f i0) = ∑ i : Fin 8, (Multiset.replicate (Int.toNat (-v i)) (f i)).count (f i0) by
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

private lemma card_pairs_le_three_card8 {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 8)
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
  -- Build a bijection f : Fin 8 → ZMod N onto A sending {0, 1} to pq0.1 and {2, 3} to pq0.2
  have h0 := hS pq0 hpq0
  have hP0s := Finset.mem_powersetCard.1 h0.1
  have hQ0s := Finset.mem_powersetCard.1 h0.2.1
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 (by omega : 0 < #pq0.1)
  obtain ⟨a1, ha10, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0s.2 ha0
  obtain ⟨a2, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #pq0.2)
  obtain ⟨a3, ha32, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0s.2 ha2
  let R := A \ (pq0.1 ∪ pq0.2)
  have hUsub : pq0.1 ∪ pq0.2 ⊆ A := Finset.union_subset hP0s.1 hQ0s.1
  have hRcard : #R = 4 := by
    have h := Finset.card_sdiff_add_card_eq_card hUsub
    rw [Finset.card_union_of_disjoint h0.2.2.1, hA, hP0s.2, hQ0s.2] at h
    exact Nat.add_right_cancel (h.trans (by omega))
  obtain ⟨a4, ha4R⟩ := Finset.card_pos.1 (by omega : 0 < #R)
  have hR3 : #(R.erase a4) = 3 := by rw [Finset.card_erase_of_mem ha4R, hRcard]
  obtain ⟨a5, ha5R⟩ := Finset.card_pos.1 (by omega : 0 < #(R.erase a4))
  have hR2 : #((R.erase a4).erase a5) = 2 := by rw [Finset.card_erase_of_mem ha5R, hR3]
  obtain ⟨a6, ha6R⟩ := Finset.card_pos.1 (by omega : 0 < #((R.erase a4).erase a5))
  obtain ⟨a7, ha76, hR2eq⟩ := pair_eq_of_mem_of_card_two hR2 ha6R
  let f : Fin 8 → ZMod N := ![a0, a1, a2, a3, a4, a5, a6, a7]
  have ha5_mem : a5 ∈ R := (Finset.mem_erase.1 ha5R).2
  have ha6_mem : a6 ∈ R := (Finset.mem_erase.1 (Finset.mem_erase.1 ha6R).2).2
  have ha7_mem' : a7 ∈ (R.erase a4).erase a5 := by rw [hR2eq]; simp
  have ha7_mem : a7 ∈ R := (Finset.mem_erase.1 (Finset.mem_erase.1 ha7_mem').2).2
  have hf_mem : ∀ i : Fin 8, f i ∈ A := by
    intro i
    fin_cases i <;> dsimp [f]
    · exact hP0s.1 ha0
    · exact hP0s.1 (by rw [hP0eq]; simp)
    · exact hQ0s.1 ha2
    · exact hQ0s.1 (by rw [hQ0eq]; simp)
    · exact (Finset.mem_sdiff.1 ha4R).1
    · exact (Finset.mem_sdiff.1 ha5_mem).1
    · exact (Finset.mem_sdiff.1 ha6_mem).1
    · exact (Finset.mem_sdiff.1 ha7_mem).1
  have hf_inj : Function.Injective f := by
    have hdisj := h0.2.2.1
    have ha1P : a1 ∈ pq0.1 := by rw [hP0eq]; simp
    have ha3Q : a3 ∈ pq0.2 := by rw [hQ0eq]; simp
    have ha54 : a5 ≠ a4 := (Finset.mem_erase.1 ha5R).1
    have ha65 : a6 ≠ a5 := (Finset.mem_erase.1 ha6R).1
    have ha64 : a6 ≠ a4 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha6R).2).1
    have ha75 : a7 ≠ a5 := (Finset.mem_erase.1 ha7_mem').1
    have ha74 : a7 ≠ a4 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha7_mem').2).1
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
      | exact absurd hij ha10.symm | exact absurd hij ha10
      | exact absurd hij ha32.symm | exact absurd hij ha32
      | exact absurd hij ha54.symm | exact absurd hij ha54
      | exact absurd hij ha64.symm | exact absurd hij ha64
      | exact absurd hij ha65.symm | exact absurd hij ha65
      | exact absurd hij ha74.symm | exact absurd hij ha74
      | exact absurd hij ha75.symm | exact absurd hij ha75
      | exact absurd hij ha76.symm | exact absurd hij ha76
      | exact absurd hij (hnePQ _ ha0 _ ha2) | exact absurd hij (hnePQ _ ha0 _ ha2).symm
      | exact absurd hij (hnePQ _ ha0 _ ha3Q) | exact absurd hij (hnePQ _ ha0 _ ha3Q).symm
      | exact absurd hij (hnePQ _ ha1P _ ha2) | exact absurd hij (hnePQ _ ha1P _ ha2).symm
      | exact absurd hij (hnePQ _ ha1P _ ha3Q) | exact absurd hij (hnePQ _ ha1P _ ha3Q).symm
      | exact absurd hij (hneRP _ ha0 _ ha4R) | exact absurd hij (hneRP _ ha0 _ ha4R).symm
      | exact absurd hij (hneRP _ ha0 _ ha5_mem) | exact absurd hij (hneRP _ ha0 _ ha5_mem).symm
      | exact absurd hij (hneRP _ ha0 _ ha6_mem) | exact absurd hij (hneRP _ ha0 _ ha6_mem).symm
      | exact absurd hij (hneRP _ ha0 _ ha7_mem) | exact absurd hij (hneRP _ ha0 _ ha7_mem).symm
      | exact absurd hij (hneRP _ ha1P _ ha4R) | exact absurd hij (hneRP _ ha1P _ ha4R).symm
      | exact absurd hij (hneRP _ ha1P _ ha5_mem) | exact absurd hij (hneRP _ ha1P _ ha5_mem).symm
      | exact absurd hij (hneRP _ ha1P _ ha6_mem) | exact absurd hij (hneRP _ ha1P _ ha6_mem).symm
      | exact absurd hij (hneRP _ ha1P _ ha7_mem) | exact absurd hij (hneRP _ ha1P _ ha7_mem).symm
      | exact absurd hij (hneRQ _ ha2 _ ha4R) | exact absurd hij (hneRQ _ ha2 _ ha4R).symm
      | exact absurd hij (hneRQ _ ha2 _ ha5_mem) | exact absurd hij (hneRQ _ ha2 _ ha5_mem).symm
      | exact absurd hij (hneRQ _ ha2 _ ha6_mem) | exact absurd hij (hneRQ _ ha2 _ ha6_mem).symm
      | exact absurd hij (hneRQ _ ha2 _ ha7_mem) | exact absurd hij (hneRQ _ ha2 _ ha7_mem).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha4R) | exact absurd hij (hneRQ _ ha3Q _ ha4R).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha5_mem) | exact absurd hij (hneRQ _ ha3Q _ ha5_mem).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha6_mem) | exact absurd hij (hneRQ _ ha3Q _ ha6_mem).symm
      | exact absurd hij (hneRQ _ ha3Q _ ha7_mem) | exact absurd hij (hneRQ _ ha3Q _ ha7_mem).symm
  have hf_img : Finset.univ.image f = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hf_mem i
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hA]
  -- Pull back any subset B ⊆ A to Finset (Fin 8)
  let pb : Finset (ZMod N) → Finset (Fin 8) := fun B => Finset.univ.filter fun i => f i ∈ B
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
  have hm0_eq : (finsetToMask8 P0, finsetToMask8 Q0) = (3, 12) := by
    rw [hP0_eq, hQ0_eq]; decide
  have hmem_m : ∀ pq ∈ S, (finsetToMask8 (pb pq.1), finsetToMask8 (pb pq.2)) ∈ mask2Pairs8 := by
    intro pq hpq
    have h := hS pq hpq
    have h1 := Finset.mem_powersetCard.1 h.1
    have h2 := Finset.mem_powersetCard.1 h.2.1
    refine mem_mask2Pairs8 (finsetToMask8_lt _) (finsetToMask8_lt _) ?_ ?_ ?_
    · rw [finsetToMask8_filter_len, hpb_card _ h1.1, h1.2]
    · rw [finsetToMask8_filter_len, hpb_card _ h2.1, h2.2]
    · exact (finsetToMask8_and_eq_zero _ _).2 ((hpb_disj _ _ h1.1 h2.1).2 h.2.2.1)
  have hcompat : ∀ pqA ∈ S, ∀ pqB ∈ S, pqA ≠ pqB →
      compatMask (finsetToMask8 (pb pqA.1), finsetToMask8 (pb pqA.2))
        (finsetToMask8 (pb pqB.1), finsetToMask8 (pb pqB.2)) = true := by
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
    · intro h; exact hci.1 ((hpb_eq _ _ hA1 hB1).1 (finsetToMask8_inj h))
    · intro h; exact hci.2.1 ((hpb_eq _ _ hA2 hB2).1 (finsetToMask8_inj h))
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hc; push_neg at hc
      exact hci.2.2.1 ⟨(hpb_eq _ _ hA1 hB2).1 (finsetToMask8_inj hc.1),
        (hpb_eq _ _ hA2 hB1).1 (finsetToMask8_inj hc.2)⟩
    · intro h; exact hci.2.2.2.1 ((hpb_disj _ _ hA1 hB2).1 ((finsetToMask8_and_eq_zero _ _).1 h))
    · intro h; exact hci.2.2.2.2.1 ((hpb_disj _ _ hB1 hA2).1 ((finsetToMask8_and_eq_zero _ _).1 h))
    · rcases hci.2.2.2.2.2 with hd | hd
      · left; exact (finsetToMask8_and_eq_zero _ _).2 ((hpb_disj _ _ hA1 hB1).2 hd)
      · right; exact (finsetToMask8_and_eq_zero _ _).2 ((hpb_disj _ _ hA2 hB2).2 hd)
  have hqk := checkNo4Clique8_sound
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

end PairClique8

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


private lemma card_inter_S_le_of_U_card8 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 8)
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
      card_pairs_le_three_card8 hv hinj hA S1
        (fun pq hpq => hPairs_spec pq (Finset.mem_filter.1 hpq).1)
        (fun pq1 h1 pq2 h2 ⟨he1, he2⟩ => by
          have m1 := (Finset.mem_filter.1 h1).2
          have m2 := (Finset.mem_filter.1 h2).2
          rw [he1, he2] at m1; omega)
    have hS2_le : #S2 ≤ 3 :=
      card_pairs_le_three_card8 hv hinj hA S2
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
      card_pairs_le_three_card8 hv hinj hA Pairs hPairs_spec fun pq1 h1 pq2 h2 ⟨he1, he2⟩ => by
        have hs1 := (hPairs_spec pq1 h1).2.2.2
        have hs2 := (hPairs_spec pq2 h2).2.2.2
        rw [he1, he2] at hs1
        exact h4 (by linear_combination -(hs1 + hs2))
    change #(S_z1 ∩ S_z2) ≤ 3 + 0; omega


private lemma card_sum4_bound_card8 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 8) :
    924 + 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤
      6 * #(A + A + A + A) + 3 * #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) := by
  classical
  let S : ZMod N → Finset (ZMod N) := fun z => (A.powersetCard 2).image fun P => 2 * z + ∑ x ∈ P, x
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image fun P => ∑ x ∈ P, x
  have hScard : ∀ z ∈ A, #(S z) = 28 := fun z _ => by
    rw [Finset.card_image_of_injOn (fun P hP Q hQ heq =>
      subset_sum_inj hv 2 hP hQ (by linear_combination heq)),
      Finset.card_powersetCard, hA]
    decide
  have hS1 : ∑ z ∈ A, #(S z) = 224 := by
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
  have hQ4_sub : Q4 ⊆ U_ord := by
    intro p hp
    have hpf := Finset.mem_filter.1 hp
    have hpo := Finset.mem_offDiag.1 hpf.1
    refine Finset.mem_filter.2 ⟨hpf.1, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have hne : u ≠ v := fun h => by
      subst h; exact hpo.2.2 (mul_two_eq_of_inj hinj hpo.1 hpo.2.1 (by linear_combination huv))
    have h2 : 2 * (u - v) = 0 := by rw [← huv]; exact hpf.2
    exact hne (mul_two_eq_of_inj hinj hu hv' (by linear_combination h2))
  have hLU : #L_ord + #U_ord = 56 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, hA] at h1; omega
  have hLD : #Alive_ord + #Dead_ord = #L_ord := by
    have h1 : Alive_ord = L_ord.filter P_Good := by
      ext p; simp [Alive_ord, L_ord, and_assoc]
    have h2 : Dead_ord = L_ord.filter fun p => ¬ P_Good p := by
      ext p; simp [Dead_ord, L_ord, and_assoc]
    rw [h1, h2]; exact Finset.card_filter_add_card_filter_not P_Good
  have hS2_le : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤ 6 * #L_ord + #Alive_ord + 3 * #U_ord + 3 * #Q4 := by
    have hpt : ∀ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
        (if P_L p then 6 else 0) + (if P_L p ∧ P_Good p then 1 else 0) +
        (if ¬ P_L p then 3 else 0) + (if P_Q4 p then 3 else 0) := by
      intro p hp
      have hpo := Finset.mem_offDiag.1 hp
      by_cases hL : P_L p
      · have hnotQ4 : ¬ P_Q4 p := fun hq =>
          (Finset.mem_filter.1 (hQ4_sub (Finset.mem_filter.2 ⟨hp, hq⟩))).2 hL
        have hle : #(S p.1 ∩ S p.2) ≤ 6 + if P_Good p then 1 else 0 := by
          simpa [S, P_Good, hA] using card_inter_S_le_of_L_even hv hinj hpo.1 hpo.2.1 hpo.2.2 hL
        by_cases hG : P_Good p
        · simp only [hL, hG, hnotQ4, and_self, not_true_eq_false, ↓reduceIte, add_zero] at hle ⊢; exact hle
        · simp only [hL, hG, hnotQ4, and_false, not_true_eq_false, ↓reduceIte, add_zero] at hle ⊢; exact hle
      · have hle : #(S p.1 ∩ S p.2) ≤ 3 + if P_Q4 p then 3 else 0 :=
          card_inter_S_le_of_U_card8 hN hv hinj hA hpo.1 hpo.2.1 hpo.2.2 hL
        by_cases hq : P_Q4 p
        · simp only [hL, hq, false_and, not_false_eq_true, ↓reduceIte, zero_add] at hle ⊢; exact hle
        · simp only [hL, hq, false_and, not_false_eq_true, ↓reduceIte, zero_add, add_zero] at hle ⊢; exact hle
    calc ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2)
        ≤ ∑ p ∈ A.offDiag, ((if P_L p then 6 else 0) + (if P_L p ∧ P_Good p then 1 else 0) +
            (if ¬ P_L p then 3 else 0) + (if P_Q4 p then 3 else 0)) := Finset.sum_le_sum hpt
      _ = 6 * #L_ord + #Alive_ord + 3 * #U_ord + 3 * #Q4 := by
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
  have hS4card : #S4 = 70 := by rw [card_powersetCard_sum hv 4, hA]; decide
  have h4A : #R4 + 70 ≤ #(A + A + A + A) := by
    rw [← hS4card, ← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 4 * 224 ≤ 6 * #R4 + ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) at hbon
  change 924 + 4 * #U_ord + #Dead_ord ≤ 6 * #(A + A + A + A) + 3 * #Q4
  omega

private lemma master_ineq_card8 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 8) :
    714 + 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤
      3 * N + 3 * #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) := by
  have hs4 := card_sum4_bound_card8 hN hv hinj hA
  have h4repr : ∀ g ∈ A + A + A + A, ∃ M : Multiset (ZMod N), M.card = 4 ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum = g := by
    intro g hg
    rcases Finset.mem_add.1 hg with ⟨abc, habc, d, hd, rfl⟩
    rcases Finset.mem_add.1 habc with ⟨ab, hab, c, hc, rfl⟩
    rcases Finset.mem_add.1 hab with ⟨a, ha, b, hb, rfl⟩
    exact ⟨{a, b, c, d}, by simp,
      fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption,
      by simp [add_assoc]⟩
  have hdual := duality_sum hN hv (by omega : 4 + 4 = #A) h4repr h4repr
  have h84 : Nat.choose 8 4 = 70 := by decide
  rw [hA, h84] at hdual
  omega

end SumBounds

section ParityHelpers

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



private lemma card_Q4_eq_zero_of_mod4_two {N : ℕ} (hN : 0 < N) (hm4 : N % 4 = 2)
    {A : Finset (ZMod N)} (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) = 0 := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases Finset.mem_filter.1 hp with ⟨hpo, h4⟩
  rcases Finset.mem_offDiag.1 hpo with ⟨hp1, hp2, hne⟩
  have h2ne : 2 * (p.1 - p.2) ≠ 0 := fun h =>
    hne (mul_two_eq_of_inj hinj hp1 hp2 (by linear_combination h))
  have hdvd : N ∣ 4 * (p.1 - p.2).val := by
    have hz : ((4 * (p.1 - p.2).val : ℕ) : ZMod N) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination h4
    exact (ZMod.natCast_eq_zero_iff _ _).1 hz
  have h2dvd : N ∣ 2 * (p.1 - p.2).val := by
    rcases hdvd with ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = 4 * m + 2 := ⟨N / 4, by omega⟩
    have hke : k % 2 = 0 := by
      have : (4 * m + 2) * k % 4 = 0 := by omega
      have : (2 * k) % 4 = 0 := by
        have h1 : (4 * m + 2) * k = 4 * (m * k) + 2 * k := by ring
        omega
      omega
    rcases Nat.even_iff.2 hke with ⟨t, rfl⟩
    exact ⟨t, by linarith⟩
  apply h2ne
  have hz : ((2 * (p.1 - p.2).val : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h2dvd
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  exact hz

private lemma card_U_even_of_valid {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} :
    Even #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  haveI : NeZero N := ⟨by omega⟩
  apply even_card_of_swap_inv
  intro p hp
  rcases Finset.mem_filter.1 hp with ⟨hpo, hnot⟩
  rcases Finset.mem_offDiag.1 hpo with ⟨hp1, hp2, hne⟩
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hp2, hp1, hne.symm⟩, ?_⟩,
    fun h => hne (congrArg Prod.fst h).symm⟩
  rintro ⟨u, hu, v, hv, huv⟩
  dsimp [Prod.swap] at huv
  exact hnot ⟨v, hv, u, hu, by linear_combination -huv⟩

private lemma card_Q4_even_of_valid {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} :
    Even #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) := by
  haveI : NeZero N := ⟨by omega⟩
  apply even_card_of_swap_inv
  intro p hp
  rcases Finset.mem_filter.1 hp with ⟨hpo, h4⟩
  rcases Finset.mem_offDiag.1 hpo with ⟨hp1, hp2, hne⟩
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hp2, hp1, hne.symm⟩, ?_⟩,
    fun h => hne (congrArg Prod.fst h).symm⟩
  dsimp [Prod.swap]
  linear_combination -h4

private lemma valid_translate {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (c : ZMod N) :
    IsValidMod (A.image (· + c)) := by
  classical
  intro m hm_card hm_sum
  have hinj : Function.Injective (fun x : ZMod N => x + c) := add_left_injective c
  let m' : ZMod N → ℕ := fun x => m (x + c)
  have hcard' : ∑ a ∈ A, m' a = #A := by
    have h1 := hm_card
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.card_image_of_injective _ hinj] at h1
    exact h1
  have hsum' : ∑ a ∈ A, (m' a : ZMod N) * a = ∑ a ∈ A, a := by
    have h1 := hm_sum
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_image (fun x _ y _ h => hinj h)] at h1
    have hL : ∑ x ∈ A, (m' x : ZMod N) * (x + c) =
        (∑ x ∈ A, (m' x : ZMod N) * x) + (∑ x ∈ A, (m' x : ZMod N)) * c := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hR : ∑ x ∈ A, (x + c) = (∑ x ∈ A, x) + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmc : ∑ x ∈ A, (m' x : ZMod N) = (#A : ZMod N) := by
      rw [← Nat.cast_sum, hcard']
    rw [hL, hmc, hR] at h1
    exact add_right_cancel h1
  have h1 := hv m' hcard' hsum'
  intro b hb
  rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩
  exact h1 a ha

private lemma mul2_inj_same_parity_oddM {M : ℕ} (hM : 0 < M) (hModd : M % 2 = 1)
    {x y : ZMod (2 * M)} (hp : x.val % 2 = y.val % 2) (heq : 2 * x = 2 * y) : x = y := by
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have hsub : 2 * (x - y) = 0 := by linear_combination heq
  have hdvd : (2 * M) ∣ 2 * (x - y).val := by
    have hz : ((2 * (x - y).val : ℕ) : ZMod (2 * M)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hsub
    exact (ZMod.natCast_eq_zero_iff _ _).1 hz
  have hlt : (x - y).val < 2 * M := ZMod.val_lt _
  have hval_ev : (x - y).val % 2 = 0 := by
    rw [val_sub_mod_two (by omega) (by omega)]; omega
  rcases hdvd with ⟨k, hk⟩
  have hk_lt : k < 2 := by
    by_contra hge
    have h2 : 2 * M * 2 ≤ 2 * M * k := Nat.mul_le_mul_left (2 * M) (by omega)
    omega
  have hk0 : k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rfl
    · exfalso; omega
  have hv0 : (x - y).val = 0 := by rw [hk0] at hk; omega
  have hxy0 : x - y = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), hv0, Nat.cast_zero]
  exact sub_eq_zero.1 hxy0

private lemma halve_even_inj {M : ℕ} (hM : 0 < M) {x y : ZMod (2 * M)}
    (hx : x.val % 2 = 0) (hy : y.val % 2 = 0)
    (heq : ((x.val / 2 : ℕ) : ZMod M) = ((y.val / 2 : ℕ) : ZMod M)) : x = y := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have h1 : x.val / 2 < M := by have := ZMod.val_lt x; omega
  have h2 : y.val / 2 < M := by have := ZMod.val_lt y; omega
  have h3 : (x.val / 2 : ℕ) = y.val / 2 := by
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  exact ZMod.val_injective (2 * M) (by omega)

private lemma halve_even_neg {M : ℕ} (hM : 0 < M) {x : ZMod (2 * M)} (hx : x.val % 2 = 0) :
    (((-x).val / 2 : ℕ) : ZMod M) = -((x.val / 2 : ℕ) : ZMod M) := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (ZMod.val_injective _ (by simpa using h))
    have hlt : x.val < 2 * M := ZMod.val_lt x
    have hneg : (-x).val = 2 * M - x.val := by rw [ZMod.neg_val, if_neg hx0]
    have hdiv : (2 * M - x.val) / 2 = M - x.val / 2 := by omega
    rw [hneg, hdiv]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

private lemma halve_even_mul2 {M : ℕ} (hM : 0 < M) {x : ZMod (2 * M)} (hx : x.val % 2 = 0) :
    (((2 * x).val / 2 : ℕ) : ZMod M) = 2 * ((x.val / 2 : ℕ) : ZMod M) := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have hlt : x.val < 2 * M := ZMod.val_lt x
  have hval : (2 * x).val = (2 * x.val) % (2 * M) := by
    have h2 : (2 : ZMod (2 * M)) = ((2 : ℕ) : ZMod (2 * M)) := by norm_num
    rw [h2, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval]
  by_cases h : x.val < M
  · have hmod : (2 * x.val) % (2 * M) = 2 * x.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show 2 * x.val / 2 = 2 * (x.val / 2) by omega, Nat.cast_mul, Nat.cast_ofNat]
  · have hmod : (2 * x.val) % (2 * M) = 2 * x.val - 2 * M := by
      have : 2 * x.val = 2 * M + (2 * x.val - 2 * M) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show (2 * x.val - 2 * M) / 2 = 2 * (x.val / 2) - M by omega]
    rw [Nat.cast_sub (by omega)]; push_cast; simp [ZMod.natCast_self]

private lemma odd_parity_proj_diff {M : ℕ} (hM : 0 < M) {x y : ZMod (2 * M)}
    (hxy : x.val % 2 = y.val % 2) :
    (((x - y).val / 2 : ℕ) : ZMod M) = ((x.val / 2 : ℕ) : ZMod M) - ((y.val / 2 : ℕ) : ZMod M) := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have hxlt : x.val < 2 * M := ZMod.val_lt x
  have hylt : y.val < 2 * M := ZMod.val_lt y
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (ZMod.val_injective _ (by simpa using h))
    have hsub : (x - y).val = (x.val + (2 * M - y.val)) % (2 * M) := by
      rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hy0]
    rw [hsub]
    by_cases hle : y.val ≤ x.val
    · have hm : (x.val + (2 * M - y.val)) % (2 * M) = x.val - y.val := by
        have : x.val + (2 * M - y.val) = 2 * M + (x.val - y.val) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show (x.val - y.val) / 2 = x.val / 2 - y.val / 2 by omega, Nat.cast_sub (by omega)]
    · have hm : (x.val + (2 * M - y.val)) % (2 * M) = x.val + (2 * M - y.val) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm, show (x.val + (2 * M - y.val)) / 2 = x.val / 2 + M - y.val / 2 by omega]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma odd_parity_proj_inj {M : ℕ} (hM : 0 < M) {x y : ZMod (2 * M)}
    (hxy : x.val % 2 = y.val % 2)
    (heq : ((x.val / 2 : ℕ) : ZMod M) = ((y.val / 2 : ℕ) : ZMod M)) : x = y := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  have h1 : x.val / 2 < M := by have := ZMod.val_lt x; omega
  have h2 : y.val / 2 < M := by have := ZMod.val_lt y; omega
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  exact ZMod.val_injective (2 * M) (by omega)

end ParityHelpers

section GenericSidonChecker

private def addDiffsMod (M v : Nat) : List Nat → List Nat → Option (List Nat)
  | [], ds => some ds
  | u :: us, ds =>
    let d1 := (v + M - u) % M
    let d2 := (u + M - v) % M
    if ds.contains d1 || ds.contains d2 || d1 == d2 then none
    else addDiffsMod M v us (d1 :: d2 :: ds)

private def noSidonGo (M : Nat) (S : List Nat)
    (recCall : List Nat → List Nat → List Nat → Bool)
    (chosen ds : List Nat) : List Nat → Bool
  | [] => true
  | v :: rest =>
    let okWith :=
      match addDiffsMod M v chosen ds with
      | none => true
      | some ds' =>
        let rest' := rest.filter fun w => S.contains ((w + M - v) % M)
        recCall (v :: chosen) rest' ds'
    okWith && noSidonGo M S recCall chosen ds rest

private def noSidonAux (M : Nat) (S : List Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => false
  | k + 1, chosen, cands, ds =>
    noSidonGo M S (noSidonAux M S k) chosen ds cands

private def checkNoSidon (M : Nat) (S : List Nat) (k : Nat) : Bool :=
  noSidonAux M S (k - 1) [0] S []

private lemma addDiffsMod_spec (M v : Nat) (us ds : List Nat)
    (hnd : ds.Nodup) (hus : ∀ u ∈ us, (v + M - u) % M ≠ (u + M - v) % M)
    (hdisj : ∀ u ∈ us, (v + M - u) % M ∉ ds ∧ (u + M - v) % M ∉ ds)
    (hpair : ∀ u1 u2, u1 ∈ us → u2 ∈ us → u1 ≠ u2 →
      (v + M - u1) % M ≠ (v + M - u2) % M ∧
      (v + M - u1) % M ≠ (u2 + M - v) % M ∧
      (u1 + M - v) % M ≠ (u2 + M - v) % M)
    (hus_nd : us.Nodup) :
    ∃ ds', addDiffsMod M v us ds = some ds' ∧ ds'.Nodup ∧
      (∀ d, d ∈ ds' ↔ d ∈ ds ∨ ∃ u ∈ us, d = (v + M - u) % M ∨ d = (u + M - v) % M) := by
  induction us generalizing ds with
  | nil => exact ⟨ds, rfl, hnd, fun d => by simp⟩
  | cons u us ih =>
    have hnd_u := List.nodup_cons.1 hus_nd
    have hne12 : (v + M - u) % M ≠ (u + M - v) % M := hus u (List.mem_cons_self ..)
    have hdisj_u := hdisj u (List.mem_cons_self ..)
    have hc1 : ds.contains ((v + M - u) % M) = false := by
      simp [List.contains_iff_mem, hdisj_u.1]
    have hc2 : ds.contains ((u + M - v) % M) = false := by
      simp [List.contains_iff_mem, hdisj_u.2]
    have hbeq : (((v + M - u) % M) == ((u + M - v) % M)) = false := beq_false_of_ne hne12
    have hnd' : ((v + M - u) % M :: (u + M - v) % M :: ds).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hdisj_u.2, hnd⟩⟩
      simp [hne12, hdisj_u.1]
    have hdisj' : ∀ u' ∈ us,
        (v + M - u') % M ∉ ((v + M - u) % M :: (u + M - v) % M :: ds) ∧
        (u' + M - v) % M ∉ ((v + M - u) % M :: (u + M - v) % M :: ds) := by
      intro u' hu'
      have hne' : u' ≠ u := fun h => hnd_u.1 (h ▸ hu')
      have hp1 := hpair u' u (List.mem_cons_of_mem _ hu') (List.mem_cons_self ..) hne'
      have hp2 := hpair u u' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hu') hne'.symm
      have hd := hdisj u' (List.mem_cons_of_mem _ hu')
      exact ⟨by simp [hp1.1, hp1.2.1, hd.1], by simp [Ne.symm hp2.2.1, hp1.2.2, hd.2]⟩
    obtain ⟨ds', hEq, hnd'', hmem⟩ := ih ((v + M - u) % M :: (u + M - v) % M :: ds) hnd'
      (fun u' hu' => hus u' (List.mem_cons_of_mem _ hu')) hdisj'
      (fun u1 u2 h1 h2 hne => hpair u1 u2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) hne)
      hnd_u.2
    refine ⟨ds', ?_, hnd'', fun d => ?_⟩
    · simp only [addDiffsMod, hc1, hc2, hbeq, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact hEq
    · rw [hmem d]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | rfl | hd) | ⟨u', hu', h⟩)
        · exact Or.inr ⟨u, Or.inl rfl, Or.inl rfl⟩
        · exact Or.inr ⟨u, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨u', Or.inr hu', h⟩
      · rintro (hd | ⟨u', rfl | hu', h⟩)
        · exact Or.inl (Or.inr (Or.inr hd))
        · rcases h with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr ⟨u', hu', h⟩

private lemma noSidonAux_sound (M : Nat) (S : List Nat) :
    ∀ (k : Nat) (chosen cands ds : List Nat),
      noSidonAux M S k chosen cands ds = true →
      ds.Nodup →
      chosen.Nodup →
      (∀ u ∈ chosen, u < M) →
      ∀ (L : List Nat), L.length = k → L.Sublist cands →
        (∀ x ∈ L, x < M) →
        (∀ a b, a ∈ L ++ chosen → b ∈ L ++ chosen → a ≠ b →
          (a + M - b) % M ≠ (b + M - a) % M) →
        (∀ a b, a ∈ L → b ∈ L → a ≠ b → (a + M - b) % M ∈ S) →
        (∀ a b, a ∈ L → b ∈ L ++ chosen → a ≠ b → (a + M - b) % M ∉ ds ∧ (b + M - a) % M ∉ ds) →
        (∀ a1 b1 a2 b2, a1 ∈ L ++ chosen → b1 ∈ L ++ chosen → a1 ≠ b1 →
          a2 ∈ L ++ chosen → b2 ∈ L ++ chosen → a2 ≠ b2 →
          (a1 + M - b1) % M = (a2 + M - b2) % M → a1 = a2 ∧ b1 = b2) →
        L.Nodup → (∀ x ∈ L, x ∉ chosen) →
        False := by
  intro k
  induction k with
  | zero =>
    intro chosen cands ds htrue
    simp [noSidonAux] at htrue
  | succ k ih =>
    intro chosen cands
    induction cands with
    | nil =>
      intro ds _ _ _ _ L hlen hsub
      have hnil := List.eq_nil_of_sublist_nil hsub
      subst hnil; simp at hlen
    | cons v rest ih_cands =>
      intro ds htrue hds_nd hch_nd hch_lt L hlen hsub hL_lt hne_neg hL_S hL_ds huniq hL_nd hL_disj
      simp only [noSidonAux, noSidonGo, Bool.and_eq_true] at htrue
      rcases htrue with ⟨hokWith, hrest⟩
      cases hsub with
      | cons _ hsub' =>
        exact ih_cands ds hrest hds_nd hch_nd hch_lt L hlen hsub' hL_lt hne_neg hL_S hL_ds huniq hL_nd hL_disj
      | cons_cons _ hsub' =>
        rename_i L'
        have hL'_len : L'.length = k := by simpa using hlen
        have hL_nd' := List.nodup_cons.1 hL_nd
        have hv_notin_ch : v ∉ chosen := hL_disj v (List.mem_cons_self ..)
        have hpair_v : ∀ u1 u2, u1 ∈ chosen → u2 ∈ chosen → u1 ≠ u2 →
            (v + M - u1) % M ≠ (v + M - u2) % M ∧
            (v + M - u1) % M ≠ (u2 + M - v) % M ∧
            (u1 + M - v) % M ≠ (u2 + M - v) % M := by
          intro u1 u2 hu1 hu2 hne12
          have hv_mem : v ∈ (v :: L') ++ chosen := by simp
          have hu1_mem : u1 ∈ (v :: L') ++ chosen := by simp [hu1]
          have hu2_mem : u2 ∈ (v :: L') ++ chosen := by simp [hu2]
          have hvu1 : v ≠ u1 := fun h => hv_notin_ch (h ▸ hu1)
          have hvu2 : v ≠ u2 := fun h => hv_notin_ch (h ▸ hu2)
          refine ⟨fun h => hne12 (huniq v u1 v u2 hv_mem hu1_mem hvu1 hv_mem hu2_mem hvu2 h).2,
            fun h => hvu2 (huniq v u1 u2 v hv_mem hu1_mem hvu1 hu2_mem hv_mem hvu2.symm h).1,
            fun h => hne12 (huniq u1 v u2 v hu1_mem hv_mem hvu1.symm hu2_mem hv_mem hvu2.symm h).1⟩
        obtain ⟨ds', hadd, hds'_nd, hds'_mem⟩ := addDiffsMod_spec M v chosen ds hds_nd
          (fun u hu => hne_neg v u (by simp) (by simp [hu]) (fun h => hv_notin_ch (h ▸ hu)))
          (fun u hu => hL_ds v u (List.mem_cons_self ..) (by simp [hu]) (fun h => hv_notin_ch (h ▸ hu)))
          hpair_v hch_nd
        rw [hadd] at hokWith
        have hsub_filt : L'.Sublist (rest.filter fun w => S.contains ((w + M - v) % M)) := by
          have auxf : ∀ (A B : List Nat) (p : Nat → Bool), A.Sublist B →
              (∀ x ∈ A, p x = true) → A.Sublist (B.filter p) := by
            intro A B p hs hp
            induction hs with
            | slnil => exact List.Sublist.slnil
            | cons b _ ihf =>
              simp only [List.filter_cons]
              split_ifs
              · exact List.Sublist.cons b (ihf hp)
              · exact ihf hp
            | cons_cons a _ ihf =>
              have ha : p a = true := hp a (List.mem_cons_self ..)
              simp only [List.filter_cons, ha, ↓reduceIte]
              exact List.Sublist.cons_cons a (ihf fun x hx => hp x (List.mem_cons_of_mem _ hx))
          refine auxf L' rest (fun w => S.contains ((w + M - v) % M)) hsub' fun w hw => ?_
          rw [List.contains_iff_mem]
          exact hL_S w v (List.mem_cons_of_mem _ hw) (List.mem_cons_self ..)
            (fun h => hL_nd'.1 (h ▸ hw))
        have hmem_eq : ∀ x, x ∈ L' ++ (v :: chosen) ↔ x ∈ (v :: L') ++ chosen := fun x => by
          simp [or_left_comm, or_assoc]
        apply ih (v :: chosen) (rest.filter fun w => S.contains ((w + M - v) % M)) ds' hokWith
          hds'_nd (List.nodup_cons.2 ⟨hv_notin_ch, hch_nd⟩)
          (fun u hu => (List.mem_cons.1 hu).elim (fun h => h ▸ hL_lt v (by simp)) (fun h => hch_lt u h))
          L' hL'_len hsub_filt
          (fun x hx => hL_lt x (List.mem_cons_of_mem _ hx))
          (fun a b ha hb hne => hne_neg a b ((hmem_eq a).1 ha) ((hmem_eq b).1 hb) hne)
          (fun a b ha hb hne => hL_S a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hne)
          ?_ (fun a1 b1 a2 b2 ha1 hb1 h1 ha2 hb2 h2 heq =>
            huniq a1 b1 a2 b2 ((hmem_eq a1).1 ha1) ((hmem_eq b1).1 hb1) h1
              ((hmem_eq a2).1 ha2) ((hmem_eq b2).1 hb2) h2 heq)
          hL_nd'.2 (fun x hx hxvc => by
            rcases List.mem_cons.1 hxvc with rfl | hxc
            · exact hL_nd'.1 hx
            · exact hL_disj x (List.mem_cons_of_mem _ hx) hxc)
        intro a b ha hb hne
        have ha_mem : a ∈ (v :: L') ++ chosen := by simp [ha]
        have hb_mem : b ∈ (v :: L') ++ chosen := (hmem_eq b).1 hb
        have hds0 := hL_ds a b (List.mem_cons_of_mem _ ha) hb_mem hne
        have hav : a ≠ v := fun h => hL_nd'.1 (h ▸ ha)
        constructor
        · intro hin
          rcases (hds'_mem _).1 hin with hd | ⟨u, hu, heq | heq⟩
          · exact hds0.1 hd
          · have hu_mem : u ∈ (v :: L') ++ chosen := by simp [hu]
            exact hav (huniq a b v u ha_mem hb_mem hne (by simp) hu_mem (fun h => hv_notin_ch (h ▸ hu)) heq).1
          · have hu_mem : u ∈ (v :: L') ++ chosen := by simp [hu]
            have h1 := huniq a b u v ha_mem hb_mem hne hu_mem (by simp) (fun h => hv_notin_ch (h.symm ▸ hu)) heq
            exact hL_disj a (List.mem_cons_of_mem _ ha) (h1.1 ▸ hu)
        · intro hin
          rcases (hds'_mem _).1 hin with hd | ⟨u, hu, heq | heq⟩
          · exact hds0.2 hd
          · have hu_mem : u ∈ (v :: L') ++ chosen := by simp [hu]
            have h1 := huniq b a v u hb_mem ha_mem hne.symm (by simp) hu_mem (fun h => hv_notin_ch (h ▸ hu)) heq
            exact hL_disj a (List.mem_cons_of_mem _ ha) (h1.2 ▸ hu)
          · have hu_mem : u ∈ (v :: L') ++ chosen := by simp [hu]
            exact hav (huniq b a u v hb_mem ha_mem hne.symm hu_mem (by simp) (fun h => hv_notin_ch (h.symm ▸ hu)) heq).2

private lemma no_sidon_of_check {M : ℕ} [NeZero M] (hM_odd : M % 2 = 1) (S : List Nat)
    (hS_sorted : S.Pairwise (· < ·)) (k : ℕ) (hk : 1 ≤ k)
    (hchk : checkNoSidon M S k = true)
    (B : Finset (ZMod M)) (hB : #B = k)
    (hdiff_S : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x - y).val ∈ S)
    (hdiff_inj : ∀ x1 ∈ B, ∀ y1 ∈ B, x1 ≠ y1 → ∀ x2 ∈ B, ∀ y2 ∈ B, x2 ≠ y2 →
      x1 - y1 = x2 - y2 → x1 = x2 ∧ y1 = y2) : False := by
  classical
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 (by omega : 0 < #B)
  let B0 : Finset (ZMod M) := B.image fun x => x - b0
  have hB0_card : #B0 = k := by
    rw [Finset.card_image_of_injective _ (sub_left_injective), hB]
  have h0_mem : (0 : ZMod M) ∈ B0 := Finset.mem_image.2 ⟨b0, hb0, sub_self b0⟩
  have hB0_diff_S : ∀ x ∈ B0, ∀ y ∈ B0, x ≠ y → (x - y).val ∈ S := by
    intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
    have hxy : x' ≠ y' := fun h => hne (by subst h; rfl)
    simpa [sub_sub_sub_cancel_right] using hdiff_S x' hx' y' hy' hxy
  have hB0_diff_inj : ∀ x1 ∈ B0, ∀ y1 ∈ B0, x1 ≠ y1 → ∀ x2 ∈ B0, ∀ y2 ∈ B0, x2 ≠ y2 →
      x1 - y1 = x2 - y2 → x1 = x2 ∧ y1 = y2 := by
    intro x1 hx1 y1 hy1 hne1 x2 hx2 y2 hy2 hne2 heq
    rcases Finset.mem_image.1 hx1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.1 hy1 with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨b2, hb2, rfl⟩
    have h := hdiff_inj a1 ha1 b1 hb1 (fun h => hne1 (by subst h; rfl))
      a2 ha2 b2 hb2 (fun h => hne2 (by subst h; rfl)) (by linear_combination heq)
    exact ⟨by rw [h.1], by rw [h.2]⟩
  let V : Finset ℕ := (B0.erase 0).image ZMod.val
  let L : List ℕ := V.sort (· ≤ ·)
  have hL_mem : ∀ n, n ∈ L ↔ n ∈ V := fun n => Finset.mem_sort (· ≤ ·)
  have hV_card : #V = k - 1 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective M),
      Finset.card_erase_of_mem h0_mem, hB0_card]
  have hL_len : L.length = k - 1 := by rw [Finset.length_sort, hV_card]
  have hL_nd : L.Nodup := Finset.sort_nodup _ _
  have hL_lt_pair : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.1 (Finset.pairwise_sort V (· ≤ ·)) i j hi hj hij
      have hne := List.nodup_iff_injective_getElem.1 hL_nd
      have hne' : L[i] ≠ L[j] := fun heq => Nat.ne_of_lt hij (Fin.mk.inj (@hne ⟨i, hi⟩ ⟨j, hj⟩ heq))
      exact lt_of_le_of_ne hle hne'
  have hL_in_S : ∀ n ∈ L, n ∈ S := by
    intro n hn
    rcases Finset.mem_image.1 ((hL_mem n).1 hn) with ⟨x, hx, rfl⟩
    rcases Finset.mem_erase.1 hx with ⟨hx0, hxB0⟩
    have h := hB0_diff_S x hxB0 0 h0_mem hx0
    rw [sub_zero] at h
    exact h
  have hsub_S : L.Sublist S := by
    have aux : ∀ (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
        (∀ x ∈ A, x ∈ B) → A.Sublist B := by
      intro A B
      induction B generalizing A with
      | nil =>
        intro _ _ hsub
        cases A with
        | nil => exact List.Sublist.slnil
        | cons a _ => exact absurd (hsub a (by simp)) (by simp)
      | cons b bs ihB =>
        intro hA hB hsub
        have hB' := List.pairwise_cons.1 hB
        cases A with
        | nil => exact List.nil_sublist _
        | cons a as =>
          have hA' := List.pairwise_cons.1 hA
          rcases List.mem_cons.1 (hsub a (by simp)) with rfl | habs
          · refine List.Sublist.cons₂ a (ihB as hA'.2 hB'.2 fun x hx => ?_)
            rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem _ hx)) with rfl | hxb
            · exact absurd (hA'.1 x hx) (lt_irrefl _)
            · exact hxb
          · refine List.Sublist.cons b (ihB (a :: as) hA hB'.2 fun x hx => ?_)
            rcases List.mem_cons.1 (hsub x hx) with rfl | hxb
            · rcases List.mem_cons.1 hx with rfl | hxa
              · exact habs
              · have hlt1 : a < x := hA'.1 x hxa
                have hlt2 : x < a := hB'.1 a habs
                omega
            · exact hxb
    exact aux L S hL_lt_pair hS_sorted hL_in_S
  have hcast_mem : ∀ n : ℕ, n ∈ L ++ [0] → (n : ZMod M) ∈ B0 ∧ n < M := by
    intro n hn
    simp only [List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · rcases Finset.mem_image.1 ((hL_mem n).1 hn) with ⟨x, hx, rfl⟩
      rw [ZMod.natCast_zmod_val]
      exact ⟨(Finset.mem_erase.1 hx).2, ZMod.val_lt x⟩
    · exact ⟨by simpa using h0_mem, NeZero.pos M⟩
  have hmod_val : ∀ a b : ℕ, a < M → b < M →
      (a + M - b) % M = ((a : ZMod M) - (b : ZMod M)).val := by
    intro a b ha hb
    have h1 : ((a + M - b) % M : ℕ) = (((a + M - b : ℕ) : ZMod M)).val := by
      rw [ZMod.val_natCast]
    rw [h1]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  apply noSidonAux_sound M S (k - 1) [0] S [] hchk List.nodup_nil (List.nodup_singleton 0)
    (fun u hu => by simp at hu; subst hu; exact NeZero.pos M)
    L hL_len hsub_S (fun x hx => (hcast_mem x (by simp [hx])).2)
    ?_ ?_ ?_ ?_ hL_nd
    (fun x hx h0 => by
      simp at h0; subst h0
      rcases Finset.mem_image.1 ((hL_mem 0).1 hx) with ⟨y, hy, hy0⟩
      exact (Finset.mem_erase.1 hy).1 (ZMod.val_injective M (by simpa using hy0)))
  · intro a b ha hb hne heq
    have ha' := hcast_mem a ha
    have hb' := hcast_mem b hb
    rw [hmod_val a b ha'.2 hb'.2, hmod_val b a hb'.2 ha'.2] at heq
    have hz : ((a : ZMod M) - (b : ZMod M)) = ((b : ZMod M) - (a : ZMod M)) :=
      ZMod.val_injective M heq
    have h2 : (2 : ZMod M) * ((a : ZMod M) - (b : ZMod M)) = 0 := by linear_combination hz
    have hM2 : ((2 * ((a : ZMod M) - (b : ZMod M)).val : ℕ) : ZMod M) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h2
    have hdvd : M ∣ 2 * ((a : ZMod M) - (b : ZMod M)).val := (ZMod.natCast_eq_zero_iff _ _).1 hM2
    have hlt := ZMod.val_lt ((a : ZMod M) - (b : ZMod M))
    have hval0 : ((a : ZMod M) - (b : ZMod M)).val = 0 := by
      rcases hdvd with ⟨q, hq⟩
      have hq2 : q < 2 := by
        by_contra hge
        have : M * 2 ≤ M * q := Nat.mul_le_mul_left M (by omega)
        omega
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
    have hab : (a : ZMod M) = (b : ZMod M) :=
      sub_eq_zero.1 (ZMod.val_injective M (by simpa using hval0))
    have hab' := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha'.2, ZMod.val_natCast_of_lt hb'.2] at hab'
    exact hne hab'
  · intro a b ha hb hne
    have ha' := hcast_mem a (by simp [ha])
    have hb' := hcast_mem b (by simp [hb])
    rw [hmod_val a b ha'.2 hb'.2]
    exact hB0_diff_S _ ha'.1 _ hb'.1 (fun h => hne (by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ha'.2, ZMod.val_natCast_of_lt hb'.2] at hv; exact hv))
  · intro a b _ _ _; exact ⟨by simp, by simp⟩
  · intro a1 b1 a2 b2 ha1 hb1 hne1 ha2 hb2 hne2 heq
    have ha1' := hcast_mem a1 ha1; have hb1' := hcast_mem b1 hb1
    have ha2' := hcast_mem a2 ha2; have hb2' := hcast_mem b2 hb2
    rw [hmod_val a1 b1 ha1'.2 hb1'.2, hmod_val a2 b2 ha2'.2 hb2'.2] at heq
    have hz := ZMod.val_injective M heq
    have hne1' : (a1 : ZMod M) ≠ (b1 : ZMod M) := fun h => hne1 (by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ha1'.2, ZMod.val_natCast_of_lt hb1'.2] at hv; exact hv)
    have hne2' : (a2 : ZMod M) ≠ (b2 : ZMod M) := fun h => hne2 (by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ha2'.2, ZMod.val_natCast_of_lt hb2'.2] at hv; exact hv)
    have h := hB0_diff_inj _ ha1'.1 _ hb1'.1 hne1' _ ha2'.1 _ hb2'.1 hne2' hz
    have h1 := congrArg ZMod.val h.1
    have h2 := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt ha1'.2, ZMod.val_natCast_of_lt ha2'.2] at h1
    rw [ZMod.val_natCast_of_lt hb1'.2, ZMod.val_natCast_of_lt hb2'.2] at h2
    exact ⟨h1, h2⟩

end GenericSidonChecker

section Endgame238

private def orbitSym119 (x : ZMod 119) : Finset (ZMod 119) :=
  (Finset.range 24).image (fun k => (2 : ZMod 119) ^ k * x) ∪
  (Finset.range 24).image (fun k => -((2 : ZMod 119) ^ k * x))

private lemma orbitSym119_unit_card :
    ∀ x : ZMod 119, x ≠ 0 → (x.val % 7 ≠ 0 ∧ x.val % 17 ≠ 0) → #(orbitSym119 x) = 48 := by
  decide +kernel

private lemma card_nonunit_119 :
    #(Finset.univ.filter fun x : ZMod 119 => x ≠ 0 ∧ (x.val % 7 = 0 ∨ x.val % 17 = 0)) = 22 := by
  decide +kernel

private lemma no_valid_238 {A : Finset (ZMod 238)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 238)))
    (hA : #A = 8)
    (hE2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (hEO : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)) : False := by
  classical
  have hQ4 : #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) = 0 :=
    card_Q4_eq_zero_of_mod4_two (by omega) (by omega) hinj
  have hM := master_ineq_card8 (by omega) hv hinj hA
  rw [hQ4] at hM
  have hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0 := by omega
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hsumEO : #E + #O = 8 := by rw [parity_card_sum, hA]
  let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
  let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hP_ev_eq : P_ev = E.offDiag ∪ O.offDiag := by
    ext ⟨x, y⟩
    simp only [P_ev, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hev⟩
      rw [val_sub_mod_two (by omega) (by omega)] at hev
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
      · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
      · omega
      · omega
      · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩
    · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩)
      · exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
      · exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
  have hdjEO : Disjoint E.offDiag O.offDiag := by
    rw [Finset.disjoint_left]
    intro p hpE hpO
    have h1 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 hpE).1).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 hpO).1).2
    omega
  have hP_ev_card : #P_ev = #E * (#E - 1) + #O * (#O - 1) := by
    rw [hP_ev_eq, Finset.card_union_of_disjoint hdjEO, Finset.offDiag_card, Finset.offDiag_card]
    have he1 : #E * #E - #E = #E * (#E - 1) := by cases #E <;> simp [Nat.mul_succ]
    have ho1 : #O * #O - #O = #O * (#O - 1) := by cases #O <;> simp [Nat.mul_succ]
    omega
  have hP_od_card : #P_od = 56 - #P_ev := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) (fun p => (p.1 - p.2).val % 2 = 0)
    have h2 : A.offDiag.filter (fun p => ¬ (p.1 - p.2).val % 2 = 0) = P_od := by
      ext p; simp only [P_od, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    change #P_ev + #(A.offDiag.filter fun p => ¬ (p.1 - p.2).val % 2 = 0) = #A.offDiag at h1
    rw [h2, Finset.offDiag_card, hA] at h1; omega
  have hAllL : ∀ p ∈ A.offDiag, ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
    intro p hp
    by_contra hnot
    have hpos : 0 < #(A.offDiag.filter fun q => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v) :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hnot⟩⟩
    omega
  let D_ev := P_ev.image fun p => p.1 - p.2
  let D_od := P_od.image fun p => p.1 - p.2
  have hinj_diff : Set.InjOn (fun p : ZMod 238 × ZMod 238 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hD_ev_card : #D_ev = #P_ev :=
    Finset.card_image_of_injOn (hinj_diff.mono (by intro p hp; exact (Finset.mem_filter.1 hp).1))
  have hD_od_card : #D_od = #P_od :=
    Finset.card_image_of_injOn (hinj_diff.mono (by intro p hp; exact (Finset.mem_filter.1 hp).1))
  have hmul2_D : ∀ d ∈ D_od ∪ D_ev, 2 * d ∈ D_ev := by
    intro d hd
    have hp : ∃ p ∈ A.offDiag, p.1 - p.2 = d := by
      rcases Finset.mem_union.1 hd with h | h
      · rcases Finset.mem_image.1 h with ⟨p, hp, rfl⟩; exact ⟨p, (Finset.mem_filter.1 hp).1, rfl⟩
      · rcases Finset.mem_image.1 h with ⟨p, hp, rfl⟩; exact ⟨p, (Finset.mem_filter.1 hp).1, rfl⟩
    rcases hp with ⟨p, hpA, rfl⟩
    rcases hAllL p hpA with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h
      rcases Finset.mem_offDiag.1 hpA with ⟨p1, p2, hne⟩
      exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have huv_ev : (u - v).val % 2 = 0 := by
      rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, huv_ev⟩, huv.symm⟩
  have hPod_le_Pev : #P_od ≤ #P_ev := by
    have hsub : D_od.image (fun d => 2 * d) ⊆ D_ev := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
      exact hmul2_D d (Finset.mem_union_left _ hd)
    have hinj2 : Set.InjOn (fun d : ZMod 238 => 2 * d) (D_od : Set (ZMod 238)) := by
      intro x hx y hy heq
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨px, hpx, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨py, hpy, rfl⟩
      exact mul2_inj_same_parity_oddM (M := 119) (by omega) (by omega)
        (by rw [(Finset.mem_filter.1 hpx).2, (Finset.mem_filter.1 hpy).2]) heq
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj2, hD_od_card, hD_ev_card] at hcard
    exact hcard
  have hE_eq2 : #E = 2 ∧ #O = 6 := by
    change 2 ≤ #E at hE2; change #E ≤ #O at hEO
    have hE4 : #E = 2 ∨ #E = 3 ∨ #E = 4 := by omega
    rcases hE4 with h | h | h
    · exact ⟨h, by omega⟩
    · have ho : #O = 5 := by omega
      rw [h, ho] at hP_ev_card; omega
    · have ho : #O = 4 := by omega
      rw [h, ho] at hP_ev_card; omega
  have hDev32 : #D_ev = 32 := by rw [hD_ev_card, hP_ev_card, hE_eq2.1, hE_eq2.2]
  let S : Finset (ZMod 119) := D_ev.image fun d => ((d.val / 2 : ℕ) : ZMod 119)
  have hS_card : #S = 32 := by
    rw [Finset.card_image_of_injOn, hDev32]
    intro x hx y hy heq
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨px, hpx, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨py, hpy, rfl⟩
    exact halve_even_inj (M := 119) (by omega) (Finset.mem_filter.1 hpx).2 (Finset.mem_filter.1 hpy).2 heq
  have hS_nz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
    have hpe := (Finset.mem_filter.1 hp).2
    have hne := (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).2.2
    have hd0 : p.1 - p.2 = 0 := halve_even_inj (M := 119) (by omega) hpe (by simp) (by simpa using hx0)
    exact hne (sub_eq_zero.1 hd0)
  have hS_neg : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
    have hpe := (Finset.mem_filter.1 hp).2
    rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1 with ⟨p1, p2, hne⟩
    have hneg_mem : -(p.1 - p.2) ∈ D_ev := by
      refine Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩, by ring⟩
      dsimp only; rw [val_sub_mod_two (by omega) (by omega)] at hpe; rw [val_sub_mod_two (by omega) (by omega)]; omega
    rw [← halve_even_neg (M := 119) (by omega) hpe]
    exact Finset.mem_image_of_mem _ hneg_mem
  have hS_mul2 : ∀ x ∈ S, 2 * x ∈ S := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
    have hpe := (Finset.mem_filter.1 hp).2
    rw [← halve_even_mul2 (M := 119) (by omega) hpe]
    exact Finset.mem_image_of_mem _ (hmul2_D (p.1 - p.2) (Finset.mem_union_right _ hd))
  have hS_pow2 : ∀ x ∈ S, ∀ k : ℕ, (2 : ZMod 119) ^ k * x ∈ S := by
    intro x hx k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', mul_assoc]; exact hS_mul2 _ ih
  by_cases hex : ∃ x ∈ S, x.val % 7 ≠ 0 ∧ x.val % 17 ≠ 0
  · rcases hex with ⟨x, hxS, h7, h17⟩
    have hsub : orbitSym119 x ⊆ S := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩; exact hS_pow2 x hxS k
      · rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩; exact hS_neg _ (hS_pow2 x hxS k)
    have hc := Finset.card_le_card hsub
    rw [orbitSym119_unit_card x (hS_nz x hxS) ⟨h7, h17⟩, hS_card] at hc
    omega
  · have hsub : S ⊆ Finset.univ.filter fun x : ZMod 119 => x ≠ 0 ∧ (x.val % 7 = 0 ∨ x.val % 17 = 0) := by
      intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hS_nz x hx, ?_⟩
      by_contra hnot
      exact hex ⟨x, hx, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
    have hc := Finset.card_le_card hsub
    rw [card_nonunit_119, hS_card] at hc
    omega

end Endgame238

section Endgame240

private lemma no_24_48_72_96 {A : Finset (ZMod 240)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 240)))
    {w1 w2 u1 u2 z1 z2 v1 v2 : ZMod 240}
    (hw1 : w1 ∈ A) (hw2 : w2 ∈ A) (hu1 : u1 ∈ A) (hu2 : u2 ∈ A)
    (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hv1 : v1 ∈ A) (hv2 : v2 ∈ A)
    (hdw : w2 - w1 = 24) (hdu : u2 - u1 = 48) (hdz : z2 - z1 = 72) (hdv : v2 - v1 = 96) : False := by
  classical
  have h120_ne : ∀ a ∈ A, ∀ b ∈ A, a - b ≠ (120 : ZMod 240) := fun a ha b hb h => by
    have h2 : 2 * a = 2 * b := by
      have h0 : (2 : ZMod 240) * 120 = 0 := by decide
      linear_combination (2 : ZMod 240) * h + h0
    have hab := hinj ha hb h2
    rw [hab, sub_self] at h
    exact absurd h (by decide)
  have hwne : w2 ≠ w1 := fun h => by rw [h, sub_self] at hdw; exact absurd hdw (by decide)
  have hune : u2 ≠ u1 := fun h => by rw [h, sub_self] at hdu; exact absurd hdu (by decide)
  have hzne : z2 ≠ z1 := fun h => by rw [h, sub_self] at hdz; exact absurd hdz (by decide)
  have hvne : v2 ≠ v1 := fun h => by rw [h, sub_self] at hdv; exact absurd hdv (by decide)
  have hms3 : ∀ a b c x y z : ZMod 240, a ∈ A → b ∈ A → c ∈ A → x ∈ A → y ∈ A → z ∈ A →
      x ≠ y → x ≠ z → y ≠ z → a + b + c = x + y + z →
      ({a, b, c} : Multiset (ZMod 240)) = ({x, y, z} : Finset (ZMod 240)).val := by
    intro a b c x y z ha hb hc hx hy hz hxy hxz hyz hsum
    apply multiset_eq_of_valid hv {a, b, c}
      (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
      {x, y, z} (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
    · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]; rfl
    · rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      linear_combination hsum
  have hu1_w1 : u1 ≠ w1 := fun h => by
    have hdiff : u2 - w2 = w2 - w1 := by linear_combination hdu - 2 * hdw + h
    have hu2w2 : u2 ≠ w2 := fun he => by rw [he, sub_self] at hdiff; exact hwne (sub_eq_zero.1 hdiff.symm)
    exact hwne (uniq_diff_of_inj hv hinj hu2 hw2 hw2 hw1 hu2w2 hdiff).2
  have hu1_z2 : u1 ≠ z2 := fun h => h120_ne u2 hu2 z1 hz1 (by linear_combination hdu + hdz + h)
  have hw1_z2 : w1 ≠ z2 := by
    intro h
    have hu2_w2 : u2 ≠ w2 := fun h' => by
      have hdiff : w1 - u1 = w2 - w1 := by linear_combination hdu - 2 * hdw - h'
      have hw1u1 : w1 ≠ u1 := fun he => hwne (sub_eq_zero.1 (by linear_combination -hdiff + he))
      exact hwne (uniq_diff_of_inj hv hinj hw1 hu1 hw2 hw1 hw1u1 hdiff).1.symm
    have hu2_z1 : u2 ≠ z1 := fun h' => h120_ne z2 hz2 u1 hu1 (by linear_combination hdz + hdu - h')
    have hw2_z1 : w2 ≠ z1 := fun h' => by
      have h96 : (96 : ZMod 240) = 0 := by linear_combination -hdw - hdz + h' - h
      exact absurd h96 (by decide)
    have hmeq := hms3 u1 w1 z2 u2 w2 z1 hu1 hw1 hz2 hu2 hw2 hz1 hu2_w2 hu2_z1 hw2_z1
      (by linear_combination -hdu - hdw + hdz)
    have hc1 : 2 ≤ ({u1, w1, z2} : Multiset (ZMod 240)).count w1 := by
      rw [← h]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
    have hc2 : ({u2, w2, z1} : Finset (ZMod 240)).val.count w1 ≤ 1 :=
      Multiset.nodup_iff_count_le_one.1 ({u2, w2, z1} : Finset (ZMod 240)).nodup w1
    rw [hmeq] at hc1; omega
  have heq1 := hms3 u2 w2 z1 u1 w1 z2 hu2 hw2 hz1 hu1 hw1 hz2 hu1_w1 hu1_z2 hw1_z2
    (by linear_combination hdu + hdw - hdz)
  have hmem_u1 : u1 ∈ ({u2, w2, z1} : Multiset (ZMod 240)) := by rw [heq1]; simp
  have hmem_w1 : w1 ∈ ({u2, w2, z1} : Multiset (ZMod 240)) := by rw [heq1]; simp
  have hmem_z2 : z2 ∈ ({u2, w2, z1} : Multiset (ZMod 240)) := by rw [heq1]; simp
  have hmem3 : ∀ {x a b c : ZMod 240}, x ∈ ({a, b, c} : Multiset (ZMod 240)) → x = a ∨ x = b ∨ x = c := by
    intro x a b c h; simpa using h
  rcases hmem3 hmem_u1 with hu12 | hu1w2 | hu1z1
  · exact hune hu12.symm
  · have hw1_z1 : w1 = z1 := by
      rcases hmem3 hmem_w1 with h | h | h
      · have : (72 : ZMod 240) = 0 := by linear_combination -hdu - hdw - h - hu1w2
        exact absurd this (by decide)
      · exact absurd h.symm hwne
      · exact h
    have hw2_z2 : w2 ≠ z2 := fun h => by
      have : (48 : ZMod 240) = 0 := by linear_combination -hdz + hdw - h + hw1_z1
      exact absurd this (by decide)
    have hw2_v1 : w2 ≠ v1 := fun h => h120_ne v2 hv2 w1 hw1 (by linear_combination hdv + hdw - h)
    have hz2_v1 : z2 ≠ v1 := fun h => by
      have hdiff : v1 - v2 = v2 - w2 := by
        have h240 : (240 : ZMod 240) = 0 := by decide
        linear_combination -2 * hdv - hdz + hdw + h + hw1_z1 - h240
      exact hvne (uniq_diff_of_inj hv hinj hv1 hv2 hv2 hw2 hvne.symm hdiff).1.symm
    have heq2 := hms3 w1 z1 v2 w2 z2 v1 hw1 hz1 hv2 hw2 hz2 hv1 hw2_z2 hw2_v1 hz2_v1
      (by linear_combination -hdw - hdz + hdv)
    have hc1 : 2 ≤ ({w1, z1, v2} : Multiset (ZMod 240)).count w1 := by
      rw [← hw1_z1]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
    have hc2 : ({w2, z2, v1} : Finset (ZMod 240)).val.count w1 ≤ 1 :=
      Multiset.nodup_iff_count_le_one.1 ({w2, z2, v1} : Finset (ZMod 240)).nodup w1
    rw [heq2] at hc1; omega
  · have hz2_w2 : z2 = w2 := by
      rcases hmem3 hmem_z2 with h | h | h
      · have : (24 : ZMod 240) = 0 := by linear_combination -hdz + hdu + h + hu1z1
        exact absurd this (by decide)
      · exact h
      · exact absurd h hzne
    have hw1_u2 : w1 = u2 := by linear_combination -hdw + hdz - hdu - hz2_w2 - hu1z1
    have hw1_z1 : w1 ≠ z1 := fun h => by
      have : (48 : ZMod 240) = 0 := by linear_combination -hdu - hw1_u2 + h - hu1z1
      exact absurd this (by decide)
    have hw1_v2 : w1 ≠ v2 := fun h => h120_ne w2 hw2 v1 hv1 (by linear_combination hdw + hdv + h)
    have hz1_v2 : z1 ≠ v2 := fun h => by
      have hdiff : v2 - v1 = v1 - w1 := by
        have h240 : (240 : ZMod 240) = 0 := by decide
        linear_combination 2 * hdv + hdu + hw1_u2 + hu1z1 + h + h240
      exact hvne (uniq_diff_of_inj hv hinj hv2 hv1 hv1 hw1 hvne hdiff).1
    have heq2 := hms3 w2 z2 v1 w1 z1 v2 hw2 hz2 hv1 hw1 hz1 hv2 hw1_z1 hw1_v2 hz1_v2
      (by linear_combination hdw + hdz - hdv)
    have hc1 : 2 ≤ ({w2, z2, v1} : Multiset (ZMod 240)).count w2 := by
      rw [hz2_w2]; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
    have hc2 : ({w1, z1, v2} : Finset (ZMod 240)).val.count w2 ≤ 1 :=
      Multiset.nodup_iff_count_le_one.1 ({w1, z1, v2} : Finset (ZMod 240)).nodup w2
    rw [heq2] at hc1; omega

private lemma zmod240_m16_classify :
    ∀ x : ZMod 240, x.val % 16 = 0 → x ≠ 0 →
      x ∈ ({80, 160} : Finset (ZMod 240)) ∨
      x ∈ ({48, 96, 144, 192} : Finset (ZMod 240)) ∨
      x ∈ ({16, 32, 64, 128, 224, 208, 176, 112} : Finset (ZMod 240)) := by
  decide +kernel

private lemma zmod240_orb8_card :
    ∀ y : ZMod 240, y ∈ ({16, 32, 64, 128, 224, 208, 176, 112} : Finset (ZMod 240)) →
      #((Finset.range 4).image (fun k => (2 : ZMod 240) ^ k * y) ∪
        (Finset.range 4).image (fun k => -((2 : ZMod 240) ^ k * y))) = 8 := by
  decide +kernel

private lemma zmod240_closed_card4 (S : Finset (ZMod 240))
    (h16 : ∀ x ∈ S, x.val % 16 = 0 ∧ x ≠ 0)
    (hneg : ∀ x ∈ S, -x ∈ S) (hmul2 : ∀ x ∈ S, 2 * x ∈ S)
    (hcard : #S = 4) : (48 : ZMod 240) ∈ S ∧ (96 : ZMod 240) ∈ S := by
  have hnot8 : ∀ x ∈ S, x ∉ ({16, 32, 64, 128, 224, 208, 176, 112} : Finset (ZMod 240)) := by
    intro x hx h8
    have hpow : ∀ k : ℕ, (2 : ZMod 240) ^ k * x ∈ S := fun k => by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ', mul_assoc]; exact hmul2 _ ih
    have hsub : (Finset.range 4).image (fun k => (2 : ZMod 240) ^ k * x) ∪
        (Finset.range 4).image (fun k => -((2 : ZMod 240) ^ k * x)) ⊆ S := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h <;> rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩
      · exact hpow k
      · exact hneg _ (hpow k)
    have hc := Finset.card_le_card hsub
    rw [zmod240_orb8_card x h8, hcard] at hc; omega
  have hex4 : ∃ x ∈ S, x ∈ ({48, 96, 144, 192} : Finset (ZMod 240)) := by
    by_contra hnot
    have hsub : S ⊆ ({80, 160} : Finset (ZMod 240)) := by
      intro x hx
      rcases zmod240_m16_classify x (h16 x hx).1 (h16 x hx).2 with h2 | h4 | h8
      · exact h2
      · exact absurd ⟨x, hx, h4⟩ hnot
      · exact absurd h8 (hnot8 x hx)
    have hc := Finset.card_le_card hsub
    rw [hcard] at hc
    have h2c : #({80, 160} : Finset (ZMod 240)) = 2 := by decide
    omega
  rcases hex4 with ⟨x, hxS, hx4⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
  rcases hx4 with rfl | rfl | rfl | rfl
  · exact ⟨hxS, by rw [show (96 : ZMod 240) = 2 * 48 by decide]; exact hmul2 48 hxS⟩
  · exact ⟨by rw [show (48 : ZMod 240) = -(2 * 96) by decide]; exact hneg _ (hmul2 96 hxS), hxS⟩
  · exact ⟨by rw [show (48 : ZMod 240) = 2 * 144 by decide]; exact hmul2 144 hxS,
           by rw [show (96 : ZMod 240) = -(144 : ZMod 240) by decide]; exact hneg 144 hxS⟩
  · exact ⟨by rw [show (48 : ZMod 240) = -(192 : ZMod 240) by decide]; exact hneg 192 hxS,
           by rw [show (96 : ZMod 240) = 2 * -(192 : ZMod 240) by decide]; exact hmul2 _ (hneg 192 hxS)⟩

private lemma zmod240_closed_card6_sub (S : Finset (ZMod 240))
    (h16 : ∀ x ∈ S, x.val % 16 = 0 ∧ x ≠ 0)
    (hneg : ∀ x ∈ S, -x ∈ S) (hmul2 : ∀ x ∈ S, 2 * x ∈ S)
    (hcard : #S = 6) : S ⊆ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) := by
  intro x hx
  rcases zmod240_m16_classify x (h16 x hx).1 (h16 x hx).2 with h2 | h4 | h8
  · exact Finset.mem_of_subset (by decide : ({80, 160} : Finset (ZMod 240)) ⊆ {80, 160, 48, 96, 144, 192}) h2
  · exact Finset.mem_of_subset (by decide : ({48, 96, 144, 192} : Finset (ZMod 240)) ⊆ {80, 160, 48, 96, 144, 192}) h4
  · exfalso
    have hpow : ∀ k : ℕ, (2 : ZMod 240) ^ k * x ∈ S := fun k => by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ', mul_assoc]; exact hmul2 _ ih
    have hsub : (Finset.range 4).image (fun k => (2 : ZMod 240) ^ k * x) ∪
        (Finset.range 4).image (fun k => -((2 : ZMod 240) ^ k * x)) ⊆ S := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h <;> rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩
      · exact hpow k
      · exact hneg _ (hpow k)
    have hc := Finset.card_le_card hsub
    rw [zmod240_orb8_card x h8, hcard] at hc; omega

private lemma no_3set_mod16_240 :
    ∀ a b : ZMod 240,
      a ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) →
      b ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) →
      b - a ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) →
      a = b - a ∨ a = a - b ∨ b = b - a ∨ b = a - b ∨ a = -a ∨ b = -b ∨ a = -b := by
  decide +kernel

private lemma mod16_sub_240 (x y : ZMod 240) : (x - y).val % 16 = (x.val + 16 - y.val % 16) % 16 := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hy0]
    have h1 : (x.val + (240 - y.val)) % 240 % 16 = (x.val + (240 - y.val)) % 16 := by omega
    rw [h1]; omega

private lemma mul2_m16_240 (x : ZMod 240) : (2 * x).val % 16 = (2 * (x.val % 16)) % 16 := by
  revert x; decide +kernel

private lemma mul2_inj_m16_8_240 (x y : ZMod 240) (hx : x.val % 16 = 8) (hy : y.val % 16 = 8)
    (heq : 2 * x = 2 * y) : x = y := by
  revert x y; decide +kernel

private lemma mul2_preimage_240 :
    (∀ x : ZMod 240, x.val % 16 = 8 → 2 * x = 48 → x = 24) ∧
    (∀ x : ZMod 240, x.val % 16 = 8 → 2 * x = 144 → x = 72) := by
  decide +kernel

private lemma q4_m16_240 (x : ZMod 240) (h4 : 2 * (2 * x) = 0) (h2 : 2 * x ≠ 0) :
    x.val % 16 = 4 ∨ x.val % 16 = 12 := by
  revert x; decide +kernel

private lemma two_mul_eq_zero_240 (z : ZMod 240) (h : 2 * z = 0) : z = 0 ∨ z = 120 := by
  revert z; decide +kernel

private lemma neg_m16_240 (x : ZMod 240) : (-x).val % 16 = (16 - x.val % 16) % 16 := by
  revert x; decide +kernel

private lemma mul2_2to1_240 {A : Finset (ZMod 240)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 240)))
    (S T : Finset (ZMod 240 × ZMod 240))
    (hS : S ⊆ A.offDiag) (hT : T ⊆ A.offDiag)
    (hmap : ∀ p ∈ S, ∃ q ∈ T, 2 * (p.1 - p.2) = q.1 - q.2) : #S ≤ 2 * #T := by
  classical
  let D_S := S.image fun p => p.1 - p.2
  let D_T := T.image fun p => p.1 - p.2
  have hinj_diff : Set.InjOn (fun p : ZMod 240 × ZMod 240 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hSc : #D_S = #S := Finset.card_image_of_injOn (hinj_diff.mono hS)
  have hTc : #D_T = #T := Finset.card_image_of_injOn (hinj_diff.mono hT)
  have hsub : D_S ⊆ D_T.biUnion fun y => D_S.filter fun x => 2 * x = y := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases hmap p hp with ⟨q, hq, hpq⟩
    exact Finset.mem_biUnion.2 ⟨q.1 - q.2, Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.2 ⟨hx, hpq⟩⟩
  have hfib : ∀ y ∈ D_T, #(D_S.filter fun x => 2 * x = y) ≤ 2 := by
    intro y _
    rcases (D_S.filter fun x => 2 * x = y).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h]; simp
    · have hx0eq := (Finset.mem_filter.1 hx0).2
      have hsub2 : D_S.filter (fun x => 2 * x = y) ⊆ {x0, x0 + 120} := by
        intro x hx
        have hxe := (Finset.mem_filter.1 hx).2
        have hz : 2 * (x - x0) = 0 := by linear_combination hxe - hx0eq
        rcases two_mul_eq_zero_240 (x - x0) hz with h0 | h120
        · simp [sub_eq_zero.1 h0]
        · simp [show x = x0 + 120 by linear_combination h120]
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc #S = #D_S := hSc.symm
    _ ≤ #(D_T.biUnion fun y => D_S.filter fun x => 2 * x = y) := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ D_T, #(D_S.filter fun x => 2 * x = y) := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ D_T, 2 := Finset.sum_le_sum hfib
    _ = 2 * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hTc]

private lemma no_valid_240_caseB {A : Finset (ZMod 240)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 240)))
    (r4 : ℕ) (hr4 : r4 = 1 ∨ r4 = 3)
    (hC5 : #(A.filter fun a => a.val % 4 = r4) = 5)
    (hother : ∀ r : ℕ, r < 4 → r ≠ r4 → #(A.filter fun a => a.val % 4 = r) = 1)
    (hP0_ev : Even #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0))
    (hP8_ev : Even #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8))
    (hP084 : #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0) +
             #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8) +
             #(A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4) = 20)
    (hP4_ge : 6 ≤ #(A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4))
    (hP4_le : #(A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4) ≤
              2 * #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8) + 2)
    (hP8_le : #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8) ≤
              #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0))
    (hD0_sub6 : #(A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0) = 6 →
      ∀ p ∈ A.offDiag, (p.1 - p.2).val % 16 = 0 →
        p.1 - p.2 ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240))) : False := by
  classical
  let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0
  let P8 := A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8
  let P4 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4
  let C5 := A.filter fun a => a.val % 4 = r4
  have hsame_m4 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x - y).val % 4 = 0 → x ∈ C5 ∧ y ∈ C5 := by
    intro x hx y hy hne hm4
    have hmod_eq : x.val % 4 = y.val % 4 := by have := mod16_sub_240 x y; omega
    by_cases hr : x.val % 4 = r4
    · exact ⟨Finset.mem_filter.2 ⟨hx, hr⟩, Finset.mem_filter.2 ⟨hy, by omega⟩⟩
    · exfalso
      have hc1 := hother (x.val % 4) (Nat.mod_lt _ (by omega)) hr
      have hle1 : #(A.filter fun a => a.val % 4 = x.val % 4) ≤ 1 := by omega
      exact hne (Finset.card_le_one.1 hle1 x (Finset.mem_filter.2 ⟨hx, rfl⟩)
        y (Finset.mem_filter.2 ⟨hy, hmod_eq.symm⟩))
  let B0 := C5.filter fun a => a.val % 8 = r4
  let B4 := C5.filter fun a => a.val % 8 = r4 + 4
  have hB_sum : #B0 + #B4 = 5 := by
    have hu : B0 ∪ B4 = C5 := by
      ext a; simp only [B0, B4, C5, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨⟨ha, h4⟩, _⟩ | ⟨⟨ha, h4⟩, _⟩ <;> exact ⟨ha, h4⟩
      · rcases h with ⟨ha, h4⟩; by_cases h8 : a.val % 8 = r4
        · left; exact ⟨⟨ha, h4⟩, h8⟩
        · right; exact ⟨⟨ha, h4⟩, by omega⟩
    have hd : Disjoint B0 B4 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hC5]
  have hP4_eq : #P4 = 2 * #B0 * #B4 := by
    have hu : P4 = (B0 ×ˢ B4) ∪ (B4 ×ˢ B0) := by
      ext ⟨x, y⟩
      simp only [P4, B0, B4, C5, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hy, hne⟩, hm8⟩
        have ⟨hxC, hyC⟩ := hsame_m4 x hx y hy hne (by omega)
        have hx4 := (Finset.mem_filter.1 hxC).2; have hy4 := (Finset.mem_filter.1 hyC).2
        have hsub := mod16_sub_240 x y
        by_cases hx8 : x.val % 8 = r4
        · left; exact ⟨⟨⟨hx, hx4⟩, hx8⟩, ⟨⟨hy, hy4⟩, by omega⟩⟩
        · right; exact ⟨⟨⟨hx, hx4⟩, by omega⟩, ⟨⟨hy, hy4⟩, by omega⟩⟩
      · rintro (⟨⟨⟨hx, hx4⟩, hx8⟩, ⟨⟨hy, hy4⟩, hy8⟩⟩ | ⟨⟨⟨hx, hx4⟩, hx8⟩, ⟨⟨hy, hy4⟩, hy8⟩⟩) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by have := mod16_sub_240 x y; omega⟩
    have hd : Disjoint (B0 ×ˢ B4) (B4 ×ˢ B0) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    rw [hu, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product]; ring
  have hB14 : (#B0 = 1 ∧ #B4 = 4) ∨ (#B0 = 4 ∧ #B4 = 1) := by
    rcases hP0_ev with ⟨k0, hk0⟩; rcases hP8_ev with ⟨k8, hk8⟩
    change #P0 = k0 + k0 at hk0; change #P8 = k8 + k8 at hk8
    change #P0 + #P8 + #P4 = 20 at hP084; change 6 ≤ #P4 at hP4_ge
    change #P4 ≤ 2 * #P8 + 2 at hP4_le; change #P8 ≤ #P0 at hP8_le
    have hb : #B0 = 0 ∨ #B0 = 1 ∨ #B0 = 2 ∨ #B0 = 3 ∨ #B0 = 4 ∨ #B0 = 5 := by omega
    rcases hb with h | h | h | h | h | h <;> simp only [h] at hB_sum hP4_eq <;> omega
  obtain ⟨r8, r8_other, hr8_card, hr8_other_card, hr8_vals⟩ :
      ∃ r8 r8o : ℕ, #(C5.filter fun a => a.val % 8 = r8) = 4 ∧
        #(C5.filter fun a => a.val % 8 = r8o) = 1 ∧
        ((r8 = r4 + 4 ∧ r8o = r4) ∨ (r8 = r4 ∧ r8o = r4 + 4)) := by
    rcases hB14 with ⟨h1, h4⟩ | ⟨h4, h1⟩
    · exact ⟨r4 + 4, r4, h4, h1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨r4, r4 + 4, h4, h1, Or.inr ⟨rfl, rfl⟩⟩
  let C4 := C5.filter fun a => a.val % 8 = r8
  have hsame_m8 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x - y).val % 8 = 0 → x ∈ C4 ∧ y ∈ C4 := by
    intro x hx y hy hne hm8
    have ⟨hxC, hyC⟩ := hsame_m4 x hx y hy hne (by omega)
    have hx4 := (Finset.mem_filter.1 hxC).2
    have hmod8 : x.val % 8 = y.val % 8 := by have := mod16_sub_240 x y; omega
    by_cases h8 : x.val % 8 = r8
    · exact ⟨Finset.mem_filter.2 ⟨hxC, h8⟩, Finset.mem_filter.2 ⟨hyC, by omega⟩⟩
    · exfalso
      have hxo : x.val % 8 = r8_other := by rcases hr8_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hle1 : #(C5.filter fun a => a.val % 8 = r8_other) ≤ 1 := by omega
      exact hne (Finset.card_le_one.1 hle1 x (Finset.mem_filter.2 ⟨hxC, hxo⟩)
        y (Finset.mem_filter.2 ⟨hyC, by omega⟩))
  let G0 := C4.filter fun a => a.val % 16 = r8
  let G8 := C4.filter fun a => a.val % 16 = r8 + 8
  have hG_sum : #G0 + #G8 = 4 := by
    have hu : G0 ∪ G8 = C4 := by
      ext a; simp only [G0, G8, C4, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨⟨ha, h8⟩, _⟩ | ⟨⟨ha, h8⟩, _⟩ <;> exact ⟨ha, h8⟩
      · rcases h with ⟨ha, h8⟩; by_cases h16 : a.val % 16 = r8
        · left; exact ⟨⟨ha, h8⟩, h16⟩
        · right; exact ⟨⟨ha, h8⟩, by rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩
    have hd : Disjoint G0 G8 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hr8_card]
  have hP8_eq : #P8 = 2 * #G0 * #G8 := by
    have hu : P8 = (G0 ×ˢ G8) ∪ (G8 ×ˢ G0) := by
      ext ⟨x, y⟩
      simp only [P8, G0, G8, C4, C5, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hy, hne⟩, hm16⟩
        have ⟨hx4, hy4⟩ := hsame_m8 x hx y hy hne (by omega)
        have hx8 := (Finset.mem_filter.1 hx4).2; have hy8 := (Finset.mem_filter.1 hy4).2
        have hx4' := (Finset.mem_filter.1 (Finset.mem_filter.1 hx4).1).2
        have hy4' := (Finset.mem_filter.1 (Finset.mem_filter.1 hy4).1).2
        have hsub := mod16_sub_240 x y
        by_cases hx16 : x.val % 16 = r8
        · left; exact ⟨⟨⟨⟨hx, hx4'⟩, hx8⟩, hx16⟩, ⟨⟨⟨hy, hy4'⟩, hy8⟩, by rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩⟩
        · right; exact ⟨⟨⟨⟨hx, hx4'⟩, hx8⟩, by rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩,
            ⟨⟨⟨hy, hy4'⟩, hy8⟩, by rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩⟩
      · rintro (⟨⟨⟨⟨hx, _⟩, _⟩, hx16⟩, ⟨⟨⟨hy, _⟩, _⟩, hy16⟩⟩ | ⟨⟨⟨⟨hx, _⟩, _⟩, hx16⟩, ⟨⟨⟨hy, _⟩, _⟩, hy16⟩⟩) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by have := mod16_sub_240 x y; omega⟩
    have hd : Disjoint (G0 ×ˢ G8) (G8 ×ˢ G0) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    rw [hu, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product]; ring
  have hP4_8 : #P4 = 8 := by rcases hB14 with ⟨h1, h4⟩ | ⟨h4, h1⟩ <;> rw [hP4_eq, h1, h4]
  have hG13 : (#G0 = 1 ∧ #G8 = 3) ∨ (#G0 = 3 ∧ #G8 = 1) := by
    change #P0 + #P8 + #P4 = 20 at hP084; change #P4 ≤ 2 * #P8 + 2 at hP4_le; change #P8 ≤ #P0 at hP8_le
    have hg : #G0 = 0 ∨ #G0 = 1 ∨ #G0 = 2 ∨ #G0 = 3 ∨ #G0 = 4 := by omega
    rcases hg with h | h | h | h | h <;> simp only [h] at hG_sum hP8_eq <;> omega
  have hP0_6 : #P0 = 6 := by
    change #P0 + #P8 + #P4 = 20 at hP084
    rcases hG13 with ⟨h1, h3⟩ | ⟨h3, h1⟩ <;> rw [h1, h3] at hP8_eq <;> omega
  obtain ⟨G, hG_card, hG_sub, hG_m16⟩ : ∃ G : Finset (ZMod 240), #G = 3 ∧ G ⊆ A ∧
      ∀ x ∈ G, ∀ y ∈ G, (x - y).val % 16 = 0 := by
    rcases hG13 with ⟨_, h3⟩ | ⟨h3, _⟩
    · refine ⟨G8, h3, fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1, ?_⟩
      intro x hx y hy; have hx' := (Finset.mem_filter.1 hx).2; have hy' := (Finset.mem_filter.1 hy).2
      have := mod16_sub_240 x y; rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · refine ⟨G0, h3, fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1, ?_⟩
      intro x hx y hy; have hx' := (Finset.mem_filter.1 hx).2; have hy' := (Finset.mem_filter.1 hy).2
      have := mod16_sub_240 x y; rcases hr8_vals with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by omega : 0 < #G)
  have hG2 : #(G.erase x0) = 2 := by rw [Finset.card_erase_of_mem hx0, hG_card]
  obtain ⟨x1, hx1'⟩ := Finset.card_pos.1 (by omega : 0 < #(G.erase x0))
  obtain ⟨x2, hx21, hG2eq⟩ := pair_eq_of_mem_of_card_two hG2 hx1'
  have hx1G : x1 ∈ G := (Finset.mem_erase.1 hx1').2
  have hx10 : x1 ≠ x0 := (Finset.mem_erase.1 hx1').1
  have hx2G : x2 ∈ G := (Finset.mem_erase.1 (by rw [hG2eq]; simp)).2
  have hx20 : x2 ≠ x0 := (Finset.mem_erase.1 (by rw [hG2eq]; simp)).1
  have hdiff_in : ∀ u ∈ G, ∀ v ∈ G, u ≠ v → u - v ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) :=
    fun u hu v hv' huv => hD0_sub6 hP0_6 (u, v) (Finset.mem_offDiag.2 ⟨hG_sub hu, hG_sub hv', huv⟩) (hG_m16 u hu v hv')
  have ha := hdiff_in x1 hx1G x0 hx0 hx10
  have hb := hdiff_in x2 hx2G x0 hx0 hx20
  have hba : (x2 - x0) - (x1 - x0) ∈ ({80, 160, 48, 96, 144, 192} : Finset (ZMod 240)) := by
    simpa [sub_sub_sub_cancel_right] using hdiff_in x2 hx2G x1 hx1G hx21
  rcases no_3set_mod16_240 (x1 - x0) (x2 - x0) ha hb hba with h | h | h | h | h | h | h
  · exact hx21 (uniq_diff_of_inj hv hinj (hG_sub hx1G) (hG_sub hx0) (hG_sub hx2G) (hG_sub hx1G) hx10 (by linear_combination h)).1.symm
  · exact hx20 (uniq_diff_of_inj hv hinj (hG_sub hx1G) (hG_sub hx0) (hG_sub hx1G) (hG_sub hx2G) hx10 (by linear_combination h)).2.symm
  · exact hx10 (uniq_diff_of_inj hv hinj (hG_sub hx2G) (hG_sub hx0) (hG_sub hx2G) (hG_sub hx1G) hx20 (by linear_combination h)).2.symm
  · exact hx21 (uniq_diff_of_inj hv hinj (hG_sub hx2G) (hG_sub hx0) (hG_sub hx1G) (hG_sub hx2G) hx20 (by linear_combination h)).1
  · exact hx10 (mul_two_eq_of_inj hinj (hG_sub hx1G) (hG_sub hx0) (by linear_combination h))
  · exact hx20 (mul_two_eq_of_inj hinj (hG_sub hx2G) (hG_sub hx0) (by linear_combination h))
  · exact hx10 (uniq_diff_of_inj hv hinj (hG_sub hx1G) (hG_sub hx0) (hG_sub hx0) (hG_sub hx2G) hx10 (by linear_combination h)).1

private lemma no_valid_240 {A : Finset (ZMod 240)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 240)))
    (hA : #A = 8)
    (hE2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (hEO : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)) : False := by
  classical
  have hM := master_ineq_card8 (by omega) hv hinj hA
  have hQ4_le := card_Q4_le_two (by omega) hv hinj
  have hU_ev := card_U_even_of_valid (by omega : 0 < 240) (A := A)
  have hQ4_ev := card_Q4_even_of_valid (by omega : 0 < 240) (A := A)
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Q4 := A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0
  have hQ4_sub : Q4 ⊆ U_ord := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, h4⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine Finset.mem_filter.2 ⟨hpo, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    exact huv_ne (mul_two_eq_of_inj hinj hu hv' (by linear_combination h4 - 2 * huv))
  have hQ4_le_U : #Q4 ≤ #U_ord := Finset.card_le_card hQ4_sub
  have hUQ_eq : #U_ord = #Q4 := by
    rcases hU_ev with ⟨ku, hku⟩
    rcases hQ4_ev with ⟨kq, hkq⟩
    change #U_ord = ku + ku at hku
    change #Q4 = kq + kq at hkq
    change #Q4 ≤ 2 at hQ4_le
    change 714 + 4 * #U_ord + _ ≤ 3 * 240 + 3 * #Q4 at hM
    omega
  have hU_eq_Q4 : U_ord = Q4 := (Finset.eq_of_subset_of_card_le hQ4_sub (by omega)).symm
  have hL_of_notQ4 : ∀ p ∈ A.offDiag, 2 * (2 * (p.1 - p.2)) ≠ 0 →
      ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
    intro p hp hnot4
    by_contra hnot
    have hpU : p ∈ U_ord := Finset.mem_filter.2 ⟨hp, hnot⟩
    rw [hU_eq_Q4] at hpU
    exact hnot4 (Finset.mem_filter.1 hpU).2
  let P_odd := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  let P2 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 2
  let P4 := A.offDiag.filter fun p => (p.1 - p.2).val % 8 = 4
  let P8 := A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 8
  let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 16 = 0
  have hpart : #P0 + #P8 + #P4 + #P2 + #P_odd = 56 := by
    have hsum : ∀ p ∈ A.offDiag,
        ((if (p.1 - p.2).val % 16 = 0 then (1 : ℕ) else 0) +
         (if (p.1 - p.2).val % 16 = 8 then 1 else 0) +
         (if (p.1 - p.2).val % 8 = 4 then 1 else 0) +
         (if (p.1 - p.2).val % 4 = 2 then 1 else 0) +
         (if (p.1 - p.2).val % 2 = 1 then 1 else 0)) = 1 := by
      intro p _
      have := Nat.mod_lt (p.1 - p.2).val (by omega : 0 < 16)
      split_ifs <;> omega
    have h1 := Finset.sum_congr rfl hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h1
    rw [Finset.offDiag_card, hA] at h1
    exact h1
  have hev_card : ∀ (pred : ZMod 240 → Prop) [DecidablePred pred],
      (∀ x, pred x → pred (-x)) → Even #(A.offDiag.filter fun p => pred (p.1 - p.2)) := by
    intro pred _ hsym
    apply even_card_of_swap_inv
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, hp'⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩,
      fun h => hne (congrArg Prod.fst h).symm⟩
    dsimp [Prod.swap]
    have : p.2 - p.1 = -(p.1 - p.2) := by ring
    rw [this]; exact hsym _ hp'
  have hP0_ev : Even #P0 := hev_card (fun x => x.val % 16 = 0) (fun x hx => by rw [neg_m16_240, hx])
  have hP8_ev : Even #P8 := hev_card (fun x => x.val % 16 = 8) (fun x hx => by rw [neg_m16_240, hx])
  have hP4_ev : Even #P4 := hev_card (fun x => x.val % 8 = 4) (fun x hx => by have := neg_m16_240 x; omega)
  have hP2_ev : Even #P2 := hev_card (fun x => x.val % 4 = 2) (fun x hx => by have := neg_m16_240 x; omega)
  have hmap_odd_2 : #P_odd ≤ 2 * #P2 := by
    apply mul2_2to1_240 hv hinj P_odd P2 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, hodd⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have hnot4 : 2 * (2 * (p.1 - p.2)) ≠ 0 := fun h4 => by
      have := q4_m16_240 (p.1 - p.2) h4 (fun h2 => hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination h2)))
      omega
    rcases hL_of_notQ4 p hpo hnot4 with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have hm4 : (u - v).val % 4 = 2 := by
      have hm16 := mul2_m16_240 (p.1 - p.2); rw [huv] at hm16; omega
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm4⟩, huv⟩
  have hmap_2_4 : #P2 ≤ 2 * #P4 := by
    apply mul2_2to1_240 hv hinj P2 P4 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, hm4⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have hnot4 : 2 * (2 * (p.1 - p.2)) ≠ 0 := fun h4 => by
      have := q4_m16_240 (p.1 - p.2) h4 (fun h2 => hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination h2)))
      omega
    rcases hL_of_notQ4 p hpo hnot4 with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have hm8 : (u - v).val % 8 = 4 := by
      have hm16 := mul2_m16_240 (p.1 - p.2); rw [huv] at hm16; omega
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm8⟩, huv⟩
  let P4' := P4 \ Q4
  have hmap_4_8 : #P4' ≤ 2 * #P8 := by
    apply mul2_2to1_240 hv hinj P4' P8
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    intro p hp
    rcases Finset.mem_sdiff.1 hp with ⟨hp4, hpnotQ⟩
    rcases Finset.mem_filter.1 hp4 with ⟨hpo, hm8⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have hnot4 : 2 * (2 * (p.1 - p.2)) ≠ 0 := fun h4 => hpnotQ (Finset.mem_filter.2 ⟨hpo, h4⟩)
    rcases hL_of_notQ4 p hpo hnot4 with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have hm16' : (u - v).val % 16 = 8 := by
      have hm16 := mul2_m16_240 (p.1 - p.2); rw [huv] at hm16; omega
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm16'⟩, huv⟩
  have hP4_le : #P4 ≤ 2 * #P8 + 2 := by
    have hs := Finset.card_sdiff_add_card_inter P4 Q4
    have hi : #(P4 ∩ Q4) ≤ #Q4 := Finset.card_le_card Finset.inter_subset_right
    change #P4' + #(P4 ∩ Q4) = #P4 at hs
    change #Q4 ≤ 2 at hQ4_le
    omega
  let D0 := P0.image fun p => p.1 - p.2
  let D8 := P8.image fun p => p.1 - p.2
  have hinj_diff : Set.InjOn (fun p : ZMod 240 × ZMod 240 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hD0_card : #D0 = #P0 := Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _))
  have hD8_card : #D8 = #P8 := Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _))
  have hD8_maps : D8.image (fun x => 2 * x) ⊆ D0 := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hpo, hm16⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have hnot4 : 2 * (2 * (p.1 - p.2)) ≠ 0 := fun h4 => by
      have := q4_m16_240 (p.1 - p.2) h4 (fun h2 => hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination h2)))
      omega
    rcases hL_of_notQ4 p hpo hnot4 with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have hm0 : (u - v).val % 16 = 0 := by
      have hm := mul2_m16_240 (p.1 - p.2); rw [huv] at hm; omega
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, huv.symm⟩
  have hD8_inj2 : Set.InjOn (fun x : ZMod 240 => 2 * x) (D8 : Set (ZMod 240)) := by
    intro x hx y hy heq
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨px, hpx, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨py, hpy, rfl⟩
    exact mul2_inj_m16_8_240 _ _ (Finset.mem_filter.1 hpx).2 (Finset.mem_filter.1 hpy).2 heq
  have hP8_le_P0 : #P8 ≤ #P0 := by
    have hc := Finset.card_le_card hD8_maps
    rw [Finset.card_image_of_injOn hD8_inj2, hD8_card, hD0_card] at hc
    exact hc
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hsumEO : #E + #O = 8 := by rw [parity_card_sum, hA]
  have hPodd_eq : #P_odd = 2 * #E * #O := by
    have h1 : P_odd = (E ×ˢ O) ∪ (O ×ˢ E) := by
      ext ⟨x, y⟩
      simp only [P_odd, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hy, _⟩, ho⟩
        rw [val_sub_mod_two (by omega) (by omega)] at ho
        rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
        rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
        · omega
        · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy1⟩⟩
        · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy0⟩⟩
        · omega
      · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy1⟩⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy0⟩⟩) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
    have hdj : Disjoint (E ×ˢ O) (O ×ˢ E) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    rw [h1, Finset.card_union_of_disjoint hdj, Finset.card_product, Finset.card_product]; ring
  have hE2_O6 : #E = 2 ∧ #O = 6 := by
    change 2 ≤ #E at hE2; change #E ≤ #O at hEO
    rcases hP0_ev with ⟨k0, hk0⟩; rcases hP8_ev with ⟨k8, hk8⟩
    rcases hP4_ev with ⟨k4, hk4⟩; rcases hP2_ev with ⟨k2, hk2⟩
    have hE_cases : #E = 2 ∨ #E = 3 ∨ #E = 4 := by omega
    rcases hE_cases with h | h | h
    · exact ⟨h, by omega⟩
    · have : #O = 5 := by omega
      rw [h, this] at hPodd_eq; omega
    · have : #O = 4 := by omega
      rw [h, this] at hPodd_eq; omega
  rw [hE2_O6.1, hE2_O6.2] at hPodd_eq
  let E0 := A.filter fun a => a.val % 4 = 0
  let E2 := A.filter fun a => a.val % 4 = 2
  let O1 := A.filter fun a => a.val % 4 = 1
  let O3 := A.filter fun a => a.val % 4 = 3
  have hE_split : #E0 + #E2 = 2 := by
    have hu : E0 ∪ E2 = E := by
      ext a; simp only [E0, E2, E, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;> exact ⟨ha, by omega⟩
      · rcases h with ⟨ha, hm⟩; by_cases h4 : a.val % 4 = 0
        · left; exact ⟨ha, h4⟩
        · right; exact ⟨ha, by omega⟩
    have hd : Disjoint E0 E2 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hE2_O6.1]
  have hO_split : #O1 + #O3 = 6 := by
    have hu : O1 ∪ O3 = O := by
      ext a; simp only [O1, O3, O, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;> exact ⟨ha, by omega⟩
      · rcases h with ⟨ha, hm⟩; by_cases h4 : a.val % 4 = 1
        · left; exact ⟨ha, h4⟩
        · right; exact ⟨ha, by omega⟩
    have hd : Disjoint O1 O3 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hE2_O6.2]
  have hP2_eq : #P2 = 2 * #E0 * #E2 + 2 * #O1 * #O3 := by
    have hu : P2 = ((E0 ×ˢ E2) ∪ (E2 ×ˢ E0)) ∪ ((O1 ×ˢ O3) ∪ (O3 ×ˢ O1)) := by
      ext ⟨x, y⟩
      simp only [P2, E0, E2, O1, O3, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      have hm := mod16_sub_240 x y
      constructor
      · rintro ⟨⟨hx, hy, _⟩, hm4⟩
        have hcases : (x.val % 4 = 0 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 0) ∨
            (x.val % 4 = 1 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 1) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)
      · rintro ((⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩) | (⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩)) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by omega⟩
    have hd1 : Disjoint (E0 ×ˢ E2) (E2 ×ˢ E0) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    have hd2 : Disjoint (O1 ×ˢ O3) (O3 ×ˢ O1) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    have hd3 : Disjoint ((E0 ×ˢ E2) ∪ (E2 ×ˢ E0)) ((O1 ×ˢ O3) ∪ (O3 ×ˢ O1)) :=
      Finset.disjoint_left.2 fun p h1 h2 => by
        have a : p.1.val % 2 = 0 := by
          rcases Finset.mem_union.1 h1 with h | h <;>
          have := (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2 <;> omega
        have b : p.1.val % 2 = 1 := by
          rcases Finset.mem_union.1 h2 with h | h <;>
          have := (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2 <;> omega
        omega
    rw [hu, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_product]
    ring
  have hD0_16 : ∀ x ∈ D0, x.val % 16 = 0 ∧ x ≠ 0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hpo, hm16⟩
    exact ⟨hm16, sub_ne_zero.2 (Finset.mem_offDiag.1 hpo).2.2⟩
  have hD0_neg : ∀ x ∈ D0, -x ∈ D0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hpo, hm16⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩, by ring⟩
    have : p.2 - p.1 = -(p.1 - p.2) := by ring
    rw [this, neg_m16_240, hm16]
  have hD0_mul2 : ∀ x ∈ D0, 2 * x ∈ D0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hpo, hm16⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have hnot4 : 2 * (2 * (p.1 - p.2)) ≠ 0 := fun h4 => by
      have := q4_m16_240 (p.1 - p.2) h4 (fun h2 => hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination h2)))
      omega
    rcases hL_of_notQ4 p hpo hnot4 with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    have hm0 : (u - v).val % 16 = 0 := by
      have hm := mul2_m16_240 (p.1 - p.2); rw [huv] at hm; omega
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, huv.symm⟩
  have hP2_cases : (#P0 = 4 ∧ #P8 = 4) ∨ (#P2 = 12 ∧ #E0 = 1 ∧ #E2 = 1 ∧ ((#O1 = 1 ∧ #O3 = 5) ∨ (#O1 = 5 ∧ #O3 = 1))) := by
    rcases hP0_ev with ⟨k0, hk0⟩; rcases hP8_ev with ⟨k8, hk8⟩
    rcases hP4_ev with ⟨k4, hk4⟩; rcases hP2_ev with ⟨k2, hk2⟩
    have hP2_vals : #P2 = 12 ∨ #P2 = 16 := by
      have he : #E0 = 0 ∨ #E0 = 1 ∨ #E0 = 2 := by omega
      have ho : #O1 = 0 ∨ #O1 = 1 ∨ #O1 = 2 ∨ #O1 = 3 ∨ #O1 = 4 ∨ #O1 = 5 ∨ #O1 = 6 := by omega
      rcases he with he | he | he <;> rcases ho with ho | ho | ho | ho | ho | ho | ho <;>
        simp only [he, ho] at hE_split hO_split hP2_eq <;> omega
    rcases hP2_vals with h12 | h16
    · right
      have he : #E0 = 0 ∨ #E0 = 1 ∨ #E0 = 2 := by omega
      have ho : #O1 = 0 ∨ #O1 = 1 ∨ #O1 = 2 ∨ #O1 = 3 ∨ #O1 = 4 ∨ #O1 = 5 ∨ #O1 = 6 := by omega
      rcases he with he | he | he <;> rcases ho with ho | ho | ho | ho | ho | ho | ho <;>
        simp only [he, ho] at hE_split hO_split hP2_eq <;> omega
    · left; omega
  rcases hP2_cases with ⟨hP0_4, hP8_4⟩ | ⟨hP2_12, hE0_1, hE2_1, hO15⟩
  · have hD0_4 : #D0 = 4 := by rw [hD0_card, hP0_4]
    have hD8_4 : #D8 = 4 := by rw [hD8_card, hP8_4]
    have h48_96 := zmod240_closed_card4 D0 hD0_16 hD0_neg hD0_mul2 hD0_4
    have h144 : (144 : ZMod 240) ∈ D0 := by
      rw [show (144 : ZMod 240) = -(96 : ZMod 240) by decide]
      exact hD0_neg 96 h48_96.2
    have hD8_img_eq : D8.image (fun x => 2 * x) = D0 :=
      Finset.eq_of_subset_of_card_le hD8_maps (by rw [Finset.card_image_of_injOn hD8_inj2, hD8_4, hD0_4])
    have h24 : (24 : ZMod 240) ∈ D8 := by
      have hm : (48 : ZMod 240) ∈ D8.image (fun x => 2 * x) := hD8_img_eq.symm ▸ h48_96.1
      rcases Finset.mem_image.1 hm with ⟨x, hx, hx48⟩
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      have hxeq := mul2_preimage_240.1 _ (Finset.mem_filter.1 hp).2 hx48
      exact hxeq ▸ hx
    have h72 : (72 : ZMod 240) ∈ D8 := by
      have hm : (144 : ZMod 240) ∈ D8.image (fun x => 2 * x) := hD8_img_eq.symm ▸ h144
      rcases Finset.mem_image.1 hm with ⟨x, hx, hx144⟩
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      have hxeq := mul2_preimage_240.2 _ (Finset.mem_filter.1 hp).2 hx144
      exact hxeq ▸ hx
    rcases Finset.mem_image.1 h24 with ⟨pw, hpw, hdw⟩
    rcases Finset.mem_image.1 h48_96.1 with ⟨pu, hpu, hdu⟩
    rcases Finset.mem_image.1 h72 with ⟨pz, hpz, hdz⟩
    rcases Finset.mem_image.1 h48_96.2 with ⟨pv, hpv, hdv⟩
    exact no_24_48_72_96 hv hinj
      (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpw).1).2.1 (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpw).1).1
      (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpu).1).2.1 (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpu).1).1
      (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpz).1).2.1 (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpz).1).1
      (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpv).1).2.1 (Finset.mem_offDiag.1 (Finset.mem_filter.1 hpv).1).1
      hdw hdu hdz hdv
  · rcases hO15 with ⟨hO1_1, hO3_5⟩ | ⟨hO1_5, hO3_1⟩
    · exact no_valid_240_caseB hv hinj 3 (Or.inr rfl) hO3_5
        (fun r hr hne => by interval_cases r <;> first | exact hE0_1 | exact hO1_1 | exact hE2_1 | omega)
        hP0_ev hP8_ev (by change #P0 + #P8 + #P4 = 20; omega) (by change 6 ≤ #P4; omega) hP4_le hP8_le_P0
        (fun h6 p hp hm16 => zmod240_closed_card6_sub D0 hD0_16 hD0_neg hD0_mul2 (by rw [hD0_card, h6])
          (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hm16⟩, rfl⟩))
    · exact no_valid_240_caseB hv hinj 1 (Or.inl rfl) hO1_5
        (fun r hr hne => by interval_cases r <;> first | exact hE0_1 | exact hE2_1 | exact hO3_1 | omega)
        hP0_ev hP8_ev (by change #P0 + #P8 + #P4 = 20; omega) (by change 6 ≤ #P4; omega) hP4_le hP8_le_P0
        (fun h6 p hp hm16 => zmod240_closed_card6_sub D0 hD0_16 hD0_neg hD0_mul2 (by rw [hD0_card, h6])
          (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hm16⟩, rfl⟩))

end Endgame240


section CycleArcs

private lemma mem_dead_of_mul2_mem_U {N : ℕ} {A : Finset (ZMod N)}
    {p q : ZMod N × ZMod N} (hp : p ∈ A.offDiag)
    (hq : q ∈ A.offDiag) (hqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v)
    (heq : 2 * (p.1 - p.2) = q.1 - q.2) :
    p ∈ A.offDiag.filter fun r =>
      (∃ u ∈ A, ∃ v ∈ A, 2 * (r.1 - r.2) = u - v) ∧
      ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (r.1 - r.2) = c0 - a0 ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0 := by
  refine Finset.mem_filter.2 ⟨hp, ⟨q.1, (Finset.mem_offDiag.1 hq).1, q.2, (Finset.mem_offDiag.1 hq).2.1, heq⟩, ?_⟩
  rintro ⟨c0, _, a0, _, hca, d, hd, b, hb, hdb, _, _⟩
  apply hqU
  refine ⟨d, hd, b, hb, ?_⟩
  rw [← heq, hca, hdb]

private lemma arc_of_period {P : ℕ} [NeZero P] (c : ZMod P → Bool)
    (hpos : 0 < #(Finset.univ.filter fun i : ZMod P => c i = true))
    (hlt : #(Finset.univ.filter fun i : ZMod P => c i = true) < P)
    (hex : #(Finset.univ.filter fun i : ZMod P => c i = true ∧ c (i + 1) = false) ≤ 1) :
    ∃ r0 : ZMod P, ∀ i : ZMod P, c i = true ↔
      ∃ m < #(Finset.univ.filter fun j : ZMod P => c j = true), i = r0 + (m : ZMod P) := by
  classical
  let T := Finset.univ.filter fun i : ZMod P => c i = true
  let Ex := Finset.univ.filter fun i : ZMod P => c i = true ∧ c (i + 1) = false
  have hEx_ne : Ex.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hstep : ∀ i : ZMod P, c i = true → c (i + 1) = true := by
      intro i hi
      by_contra hf
      have hf' : c (i + 1) = false := by cases h : c (i + 1) <;> simp_all
      have hm : i ∈ Ex := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hf'⟩
      rw [hemp] at hm; simp at hm
    obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hpos
    have hx0' : c x0 = true := (Finset.mem_filter.1 hx0).2
    have hall : ∀ n : ℕ, c (x0 + (n : ZMod P)) = true := fun n => by
      induction n with
      | zero => simpa using hx0'
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep _ ih
    have hT_univ : T = Finset.univ := by
      ext y; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hy := hall (y - x0).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hy; exact Iff.intro (fun _ => trivial) (fun _ => hy)
    have hTc : #T = P := by rw [hT_univ, Finset.card_univ, ZMod.card]
    change #T < P at hlt; omega
  obtain ⟨e, he⟩ := hEx_ne
  have he_eq : Ex = {e} := Finset.eq_singleton_iff_unique_mem.2
    ⟨he, fun x hx => Finset.card_le_one.1 hex x hx e he⟩
  have he_true : c e = true := (Finset.mem_filter.1 he).2.1
  have he_false : c (e + 1) = false := (Finset.mem_filter.1 he).2.2
  have hback_step : ∀ i : ZMod P, i ≠ e → c i = true → c (i + 1) = true := by
    intro i hne hi
    by_contra hf
    have hf' : c (i + 1) = false := by cases h : c (i + 1) <;> simp_all
    have hm : i ∈ Ex := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hf'⟩
    rw [he_eq, Finset.mem_singleton] at hm
    exact hne hm
  let S_f := (Finset.range P).filter fun m : ℕ => c (e + 1 + (m : ZMod P)) = true
  have hSf_card : #S_f = #T := by
    have hbij : T = S_f.image (fun m : ℕ => e + 1 + (m : ZMod P)) := by
      ext y
      simp only [T, S_f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hy
        refine ⟨(y - (e + 1)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
        · rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hy
        · rw [ZMod.natCast_zmod_val, add_sub_cancel]
      · rintro ⟨m, ⟨_, hm⟩, rfl⟩; exact hm
    rw [hbij, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have haP : a < P := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hbP : b < P := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    have hcast : (a : ZMod P) = (b : ZMod P) := add_left_cancel hab
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt haP, ZMod.val_natCast_of_lt hbP] at hv
    exact hv
  have hup : ∀ m : ℕ, m + 1 < P → c (e + 1 + (m : ZMod P)) = true → c (e + 1 + ((m + 1 : ℕ) : ZMod P)) = true := by
    intro m hm hcm
    have hne : e + 1 + (m : ZMod P) ≠ e := by
      intro heq
      have h1 : ((m + 1 : ℕ) : ZMod P) = 0 := by
        push_cast; linear_combination heq
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv
      omega
    have hstep := hback_step _ hne hcm
    rw [Nat.cast_succ]; simpa [add_assoc] using hstep
  have hup_all : ∀ a b : ℕ, a ≤ b → b < P → c (e + 1 + (a : ZMod P)) = true → c (e + 1 + (b : ZMod P)) = true := by
    intro a b hab hb ha
    induction b with
    | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; exact ha
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact ha
      · exact hup b hb (ih (by omega) (by omega))
  have hSf_eq : S_f = Finset.Ico (P - #T) P := by
    obtain ⟨m0, hm0_mem, hm0_min⟩ := Finset.exists_min_image S_f id (Finset.card_pos.1 (by rw [hSf_card]; exact hpos))
    have hm0P : m0 < P := Finset.mem_range.1 (Finset.mem_filter.1 hm0_mem).1
    have hm0_true : c (e + 1 + (m0 : ZMod P)) = true := (Finset.mem_filter.1 hm0_mem).2
    have hSf_ico : S_f = Finset.Ico m0 P := by
      ext m
      simp only [S_f, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro hm
        exact ⟨hm0_min m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm.1, hm.2⟩), hm.1⟩
      · rintro ⟨hle, hlt'⟩
        exact ⟨hlt', hup_all m0 m hle hlt' hm0_true⟩
    have hc : P - m0 = #T := by
      have h1 := congrArg Finset.card hSf_ico
      rw [hSf_card, Nat.card_Ico] at h1; exact h1.symm
    have hm0_eq : m0 = P - #T := by omega
    rw [hSf_ico, hm0_eq]
  refine ⟨e + 1 + ((P - #T : ℕ) : ZMod P), fun i => ?_⟩
  constructor
  · intro hi
    have hm : (i - (e + 1)).val ∈ S_f := Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hi⟩
    rw [hSf_eq, Finset.mem_Ico] at hm
    refine ⟨(i - (e + 1)).val - (P - #T), by change _ < #T; omega, ?_⟩
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hm.1, ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro ⟨m, hm, rfl⟩
    change m < #T at hm; change #T < P at hlt
    have hmem : (P - #T) + m ∈ S_f := by rw [hSf_eq, Finset.mem_Ico]; omega
    have h1 := (Finset.mem_filter.1 hmem).2
    rw [Nat.cast_add, ← add_assoc] at h1
    exact h1

private lemma card_of_zero_exits {P : ℕ} [NeZero P] (c : ZMod P → Bool)
    (hex : #(Finset.univ.filter fun i : ZMod P => c i = true ∧ c (i + 1) = false) = 0) :
    #(Finset.univ.filter fun i : ZMod P => c i = true) = 0 ∨
    #(Finset.univ.filter fun i : ZMod P => c i = true) = P := by
  classical
  let T := Finset.univ.filter fun i : ZMod P => c i = true
  by_cases h0 : #T = 0
  · exact Or.inl h0
  · right
    have hstep : ∀ i : ZMod P, c i = true → c (i + 1) = true := by
      intro i hi
      by_contra hf
      have hf' : c (i + 1) = false := by cases h : c (i + 1) <;> simp_all
      have hpos : 0 < #(Finset.univ.filter fun j : ZMod P => c j = true ∧ c (j + 1) = false) :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hf'⟩⟩
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    have hall : ∀ n : ℕ, c (x0 + (n : ZMod P)) = true := fun n => by
      induction n with
      | zero => simpa using (Finset.mem_filter.1 hx0).2
      | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep _ ih
    have hT_univ : T = Finset.univ := by
      ext y; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hy := hall (y - x0).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hy; exact Iff.intro (fun _ => trivial) (fun _ => hy)
    change #T = P; rw [hT_univ, Finset.card_univ, ZMod.card]

private lemma card_le_exits_of_no_dead {P : ℕ} [NeZero P] (c : ZMod P → Bool)
    (hlt : #(Finset.univ.filter fun i : ZMod P => c i = true) < P)
    (hdead : #(Finset.univ.filter fun i : ZMod P => c i = true ∧ c (i + 1) = true ∧ c (i + 2) = false) = 0) :
    #(Finset.univ.filter fun i : ZMod P => c i = true) ≤
    #(Finset.univ.filter fun i : ZMod P => c i = true ∧ c (i + 1) = false) := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  have hci : c i = true := (Finset.mem_filter.1 hi).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hci, ?_⟩
  by_contra hf
  have hci1 : c (i + 1) = true := by cases h : c (i + 1) <;> simp_all
  have hex_f : ∃ n, n < P ∧ c (i + (n : ZMod P)) = false := by
    by_contra hall
    push Not at hall
    have hT_univ : (Finset.univ.filter fun j : ZMod P => c j = true) = Finset.univ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy := hall (y - i).val (ZMod.val_lt _)
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hy
      cases h : c y <;> simp_all
    have : #(Finset.univ.filter fun j : ZMod P => c j = true) = P := by
      rw [hT_univ, Finset.card_univ, ZMod.card]
    omega
  let m := Nat.find hex_f
  have hm_spec : m < P ∧ c (i + (m : ZMod P)) = false := Nat.find_spec hex_f
  have hm_min : ∀ k < m, ¬ (k < P ∧ c (i + (k : ZMod P)) = false) := fun k hk => Nat.find_min hex_f hk
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    rcases (show m = 0 ∨ m = 1 by omega) with hm0 | hm1
    · have := hm_spec.2; rw [hm0] at this; simp [hci] at this
    · have := hm_spec.2; rw [hm1] at this; simp [hci1] at this
  have ht1 : c (i + ((m - 2 : ℕ) : ZMod P)) = true := by
    have hne := hm_min (m - 2) (by omega)
    have h1 : ¬ c (i + ((m - 2 : ℕ) : ZMod P)) = false := fun h => hne ⟨by omega, h⟩
    cases hc : c (i + ((m - 2 : ℕ) : ZMod P)) <;> simp_all
  have ht2 : c (i + ((m - 2 : ℕ) : ZMod P) + 1) = true := by
    have hne := hm_min (m - 1) (by omega)
    have h1 : ¬ c (i + ((m - 1 : ℕ) : ZMod P)) = false := fun h => hne ⟨by omega, h⟩
    have heq : i + ((m - 2 : ℕ) : ZMod P) + 1 = i + ((m - 1 : ℕ) : ZMod P) := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, show m - 2 + 1 = m - 1 by omega]
    rw [heq]; cases hc : c (i + ((m - 1 : ℕ) : ZMod P)) <;> simp_all
  have ht3 : c (i + ((m - 2 : ℕ) : ZMod P) + 2) = false := by
    have heq : i + ((m - 2 : ℕ) : ZMod P) + 2 = i + (m : ZMod P) := by
      rw [add_assoc, show (2 : ZMod P) = ((2 : ℕ) : ZMod P) by norm_num, ← Nat.cast_add, show m - 2 + 2 = m by omega]
    rw [heq]; exact hm_spec.2
  have hpos : 0 < #(Finset.univ.filter fun j : ZMod P => c j = true ∧ c (j + 1) = true ∧ c (j + 2) = false) :=
    Finset.card_pos.2 ⟨i + ((m - 2 : ℕ) : ZMod P), Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1, ht2, ht3⟩⟩
  omega

private lemma arc9_plus_one_of_period30 (c : ZMod 30 → Bool)
    (hcard : #(Finset.univ.filter fun i : ZMod 30 => c i = true) = 10)
    (hex : #(Finset.univ.filter fun i : ZMod 30 => c i = true ∧ c (i + 1) = false) = 2)
    (hdead : #(Finset.univ.filter fun i : ZMod 30 => c i = true ∧ c (i + 1) = true ∧ c (i + 2) = false) ≤ 1) :
    ∃ (r0 : ZMod 30) (k : ℕ), k < 30 ∧ ∀ i : ZMod 30, c i = true →
      (∃ m : ℕ, m < 9 ∧ i = r0 + (m : ZMod 30)) ∨ i = r0 + (k : ZMod 30) := by
  classical
  let Ex := Finset.univ.filter fun i : ZMod 30 => c i = true ∧ c (i + 1) = false
  let Dead := Finset.univ.filter fun i : ZMod 30 => c i = true ∧ c (i + 1) = true ∧ c (i + 2) = false
  have hiso : ∃ e ∈ Ex, c (e - 1) = false := by
    by_contra hnot
    push Not at hnot
    have hsub : Ex.image (fun e => e - 1) ⊆ Dead := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨e, he, rfl⟩
      have he' := Finset.mem_filter.1 he
      have hm1 : c (e - 1) = true := by
        have := hnot e he; cases h : c (e - 1) <;> simp_all
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hm1, ?_, ?_⟩
      · simpa using he'.2.1
      · rw [show e - 1 + 2 = e + 1 by ring]; exact he'.2.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (sub_left_injective)] at hc
    change #Ex ≤ #Dead at hc; change #Ex = 2 at hex; change #Dead ≤ 1 at hdead; omega
  rcases hiso with ⟨e, he, hem1⟩
  have he_t : c e = true := (Finset.mem_filter.1 he).2.1
  let c' : ZMod 30 → Bool := fun i => if i = e then false else c i
  have hT' : #(Finset.univ.filter fun i : ZMod 30 => c' i = true) = 9 := by
    have heq : (Finset.univ.filter fun i : ZMod 30 => c' i = true) =
        (Finset.univ.filter fun i : ZMod 30 => c i = true).erase e := by
      ext i; simp only [c', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases h : i = e
      · subst h; simp
      · simp [h]
    have he_mem : e ∈ Finset.univ.filter (fun i : ZMod 30 => c i = true) := Finset.mem_filter.2 ⟨Finset.mem_univ _, he_t⟩
    rw [heq, Finset.card_erase_of_mem he_mem, hcard]
  have hEx' : #(Finset.univ.filter fun i : ZMod 30 => c' i = true ∧ c' (i + 1) = false) ≤ 1 := by
    have hsub : (Finset.univ.filter fun i : ZMod 30 => c' i = true ∧ c' (i + 1) = false) ⊆ Ex.erase e := by
      intro i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have hne : i ≠ e := fun h => by subst h; simp [c'] at hi'
      refine Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · simpa [c', hne] using hi'.1
      · by_cases h1 : i + 1 = e
        · exfalso
          have hi_eq : i = e - 1 := by linear_combination h1
          rw [hi_eq] at hi'; simp [c', hne, hem1] at hi'
        · simpa [c', h1] using hi'.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he, hex] at hc; exact hc
  obtain ⟨r0, hr0⟩ := arc_of_period c' (by omega) (by omega) hEx'
  rw [hT'] at hr0
  refine ⟨r0, (e - r0).val, ZMod.val_lt _, fun i hi => ?_⟩
  by_cases hie : i = e
  · right; rw [hie, ZMod.natCast_zmod_val, add_sub_cancel]
  · left; rcases (hr0 i).1 (by simp [c', hie, hi]) with ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

end CycleArcs

section Endgame242

private def S242_arc16 : List Nat := [1, 2, 4, 7, 8, 9, 14, 16, 18, 23, 28, 32, 36, 49, 56, 57, 64, 65, 72, 85, 89, 93, 98, 103, 105, 107, 112, 113, 114, 117, 119, 120]
private def S242_arc11_11Z : List Nat := [1, 2, 4, 7, 8, 11, 14, 16, 22, 28, 32, 33, 44, 55, 56, 57, 64, 65, 66, 77, 88, 89, 93, 99, 105, 107, 110, 113, 114, 117, 119, 120]

private lemma S242_arc16_sorted : S242_arc16.Pairwise (· < ·) := by decide +kernel
private lemma S242_arc11_11Z_sorted : S242_arc11_11Z.Pairwise (· < ·) := by decide +kernel
private lemma S242_arc16_noSidon6 : checkNoSidon 121 S242_arc16 6 = true := by decide +kernel
private lemma S242_arc11_11Z_noSidon6 : checkNoSidon 121 S242_arc11_11Z 6 = true := by decide +kernel

private lemma zmod121_pow2_55 : (2 : ZMod 121) ^ 55 = -1 := by decide +kernel
private lemma zmod121_pow2_110 : (2 : ZMod 121) ^ 110 = 1 := by decide +kernel

private lemma zmod121_unit_repr :
    ∀ x : ZMod 121, x.val % 11 ≠ 0 →
      ∃ i : ZMod 55, x = (2 : ZMod 121) ^ i.val ∨ x = -((2 : ZMod 121) ^ i.val) := by
  decide +kernel

private lemma zmod121_unit_inj :
    ∀ i j : ZMod 55,
      ((2 : ZMod 121) ^ i.val = (2 : ZMod 121) ^ j.val → i = j) ∧
      ((2 : ZMod 121) ^ i.val ≠ -((2 : ZMod 121) ^ j.val)) := by
  decide +kernel

private lemma zmod121_mul2_pow (i : ZMod 55) :
    (2 : ZMod 121) * (2 : ZMod 121) ^ i.val = (2 : ZMod 121) ^ (i + 1).val ∨
    (2 : ZMod 121) * (2 : ZMod 121) ^ i.val = -((2 : ZMod 121) ^ (i + 1).val) := by
  revert i; decide +kernel

private lemma zmod121_11Z_repr :
    ∀ x : ZMod 121, x ≠ 0 → x.val % 11 = 0 →
      ∃ j : ZMod 5, x = 11 * (2 : ZMod 121) ^ j.val ∨ x = -(11 * (2 : ZMod 121) ^ j.val) := by
  decide +kernel

private lemma zmod121_11Z_inj :
    ∀ i j : ZMod 5,
      (11 * (2 : ZMod 121) ^ i.val = 11 * (2 : ZMod 121) ^ j.val → i = j) ∧
      (11 * (2 : ZMod 121) ^ i.val ≠ -(11 * (2 : ZMod 121) ^ j.val)) := by
  decide +kernel

private lemma zmod121_11Z_mul2 (j : ZMod 5) :
    (2 : ZMod 121) * (11 * (2 : ZMod 121) ^ j.val) = 11 * (2 : ZMod 121) ^ (j + 1).val ∨
    (2 : ZMod 121) * (11 * (2 : ZMod 121) ^ j.val) = -(11 * (2 : ZMod 121) ^ (j + 1).val) := by
  revert j; decide +kernel

private lemma zmod121_arc16_mem :
    ∀ m < 16, (((2 : ZMod 121) ^ m).val ∈ S242_arc16) ∧ ((-((2 : ZMod 121) ^ m)).val ∈ S242_arc16) := by
  decide +kernel

private lemma zmod121_arc11_11Z_mem :
    (∀ m < 11, (((2 : ZMod 121) ^ m).val ∈ S242_arc11_11Z) ∧ ((-((2 : ZMod 121) ^ m)).val ∈ S242_arc11_11Z)) ∧
    (∀ x : ZMod 121, x ≠ 0 → x.val % 11 = 0 → x.val ∈ S242_arc11_11Z) := by
  decide +kernel

private lemma zmod121_unit_mul_inv (k : ℕ) :
    (2 : ZMod 121) ^ k * (2 : ZMod 121) ^ (110 - k % 110) = 1 := by
  have hk : k % 110 < 110 := Nat.mod_lt k (by omega)
  have h1 : (2 : ZMod 121) ^ k = (2 : ZMod 121) ^ (k % 110) := by
    conv_lhs => rw [← Nat.div_add_mod k 110, pow_add, pow_mul, zmod121_pow2_110, one_pow, one_mul]
  rw [h1, ← pow_add, Nat.add_sub_of_le (le_of_lt hk), zmod121_pow2_110]

private lemma zmod121_unit_mul_pow_cancel (r0 : ZMod 55) (m : ℕ) :
    (2 : ZMod 121) ^ (110 - r0.val % 110) * (2 : ZMod 121) ^ (r0 + (m : ZMod 55)).val = (2 : ZMod 121) ^ m ∨
    (2 : ZMod 121) ^ (110 - r0.val % 110) * (2 : ZMod 121) ^ (r0 + (m : ZMod 55)).val = -((2 : ZMod 121) ^ m) := by
  have h1 : ∀ a b : ZMod 55,
      (2 : ZMod 121) ^ (110 - a.val % 110) * (2 : ZMod 121) ^ (a + b).val = (2 : ZMod 121) ^ b.val ∨
      (2 : ZMod 121) ^ (110 - a.val % 110) * (2 : ZMod 121) ^ (a + b).val = -((2 : ZMod 121) ^ b.val) := by
    decide +kernel
  have h2 : ∀ k : ℕ, (2 : ZMod 121) ^ (k : ZMod 55).val = (2 : ZMod 121) ^ k ∨
      (2 : ZMod 121) ^ (k : ZMod 55).val = -((2 : ZMod 121) ^ k) := by
    intro k
    rw [ZMod.val_natCast]
    rcases Nat.even_or_odd (k / 55) with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      conv_rhs => rw [← Nat.div_add_mod k 55, ht, show 55 * (t + t) = 55 * 2 * t by ring, pow_add, pow_mul, pow_mul, zmod121_pow2_55]
      norm_num
    · right
      conv_rhs => rw [← Nat.div_add_mod k 55, ht, show 55 * (2 * t + 1) = 55 * 2 * t + 55 by ring, pow_add, pow_add, pow_mul, pow_mul, zmod121_pow2_55]
      norm_num
  rcases h1 r0 (m : ZMod 55) with h | h <;> rcases h2 m with h' | h'
  · left; rw [h, h']
  · right; rw [h, h']
  · right; rw [h, h']
  · left; rw [h, h', neg_neg]

private lemma zmod121_ne11_unit :
    ∀ i : ZMod 55, ((2 : ZMod 121) ^ i.val).val % 11 ≠ 0 ∧ (-((2 : ZMod 121) ^ i.val)).val % 11 ≠ 0 := by
  decide +kernel

private lemma zmod121_eq11_11Z :
    ∀ j : ZMod 5, (11 * (2 : ZMod 121) ^ j.val).val % 11 = 0 ∧ (-(11 * (2 : ZMod 121) ^ j.val)).val % 11 = 0 := by
  decide +kernel

private lemma zmod121_mul_eq11 :
    ∀ a b : ZMod 121, b.val % 11 = 0 → (a * b).val % 11 = 0 := by
  decide +kernel

private lemma no_valid_242 {A : Finset (ZMod 242)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 242)))
    (hA : #A = 8)
    (hE2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (hEO : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)) : False := by
  classical
  have hQ4 : #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) = 0 :=
    card_Q4_eq_zero_of_mod4_two (by omega) (by omega) hinj
  have hM := master_ineq_card8 (by omega) hv hinj hA
  rw [hQ4] at hM
  have hU_ev := card_U_even_of_valid (by omega : 0 < 242) (A := A)
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hU_le2 : #U_ord ≤ 2 := by
    rcases hU_ev with ⟨k, hk⟩
    change #U_ord = k + k at hk
    change 714 + 4 * #U_ord + _ ≤ 3 * 242 + 3 * 0 at hM
    omega
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hsumEO : #E + #O = 8 := by rw [parity_card_sum, hA]
  let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
  let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hP_ev_eq : P_ev = E.offDiag ∪ O.offDiag := by
    ext ⟨x, y⟩
    simp only [P_ev, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hev⟩
      rw [val_sub_mod_two (by omega) (by omega)] at hev
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
      · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
      · omega
      · omega
      · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩
    · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩) <;>
      exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
  have hdjEO : Disjoint E.offDiag O.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
    have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
    have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
  have hP_ev_card : #P_ev = #E * (#E - 1) + #O * (#O - 1) := by
    rw [hP_ev_eq, Finset.card_union_of_disjoint hdjEO, Finset.offDiag_card, Finset.offDiag_card]
    have he1 : #E * #E - #E = #E * (#E - 1) := by cases #E <;> simp [Nat.mul_succ]
    have ho1 : #O * #O - #O = #O * (#O - 1) := by cases #O <;> simp [Nat.mul_succ]
    omega
  have hP_od_card : #P_od = 56 - #P_ev := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) (fun p => (p.1 - p.2).val % 2 = 0)
    have h2 : A.offDiag.filter (fun p => ¬ (p.1 - p.2).val % 2 = 0) = P_od := by
      ext p; simp only [P_od, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    change #P_ev + #(A.offDiag.filter fun p => ¬ (p.1 - p.2).val % 2 = 0) = #A.offDiag at h1
    rw [h2, Finset.offDiag_card, hA] at h1; omega
  let L_od := P_od \ U_ord
  have hLod_le : #L_od ≤ #P_ev := by
    let D_Lod := L_od.image fun p => p.1 - p.2
    let D_ev := P_ev.image fun p => p.1 - p.2
    have hinj_diff : Set.InjOn (fun p : ZMod 242 × ZMod 242 => p.1 - p.2) (A.offDiag : Set _) := by
      intro p hp q hq heq
      rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
      rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
      have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
      exact Prod.ext h.1 h.2
    have hsub : D_Lod.image (fun d => 2 * d) ⊆ D_ev := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
      rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
      rcases Finset.mem_sdiff.1 hp with ⟨hpod, hnotU⟩
      have hpo := (Finset.mem_filter.1 hpod).1
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot; exact hnotU (Finset.mem_filter.2 ⟨hpo, hnot⟩)
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      have huv_ev : (u - v).val % 2 = 0 := by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, huv_ev⟩, huv.symm⟩
    have hinj2 : Set.InjOn (fun d : ZMod 242 => 2 * d) (D_Lod : Set (ZMod 242)) := by
      intro x hx y hy heq
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨px, hpx, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨py, hpy, rfl⟩
      exact mul2_inj_same_parity_oddM (M := 121) (by omega) (by omega)
        (by rw [(Finset.mem_filter.1 (Finset.mem_sdiff.1 hpx).1).2,
                (Finset.mem_filter.1 (Finset.mem_sdiff.1 hpy).1).2]) heq
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj2,
      Finset.card_image_of_injOn (hinj_diff.mono ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))),
      Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _))] at hc
    exact hc
  have hPod_le : #P_od ≤ #P_ev + 2 := by
    have hs := Finset.card_sdiff_add_card_inter P_od U_ord
    have hi : #(P_od ∩ U_ord) ≤ #U_ord := Finset.card_le_card Finset.inter_subset_right
    change #L_od + #(P_od ∩ U_ord) = #P_od at hs
    omega
  have hE2_O6 : #E = 2 ∧ #O = 6 := by
    change 2 ≤ #E at hE2; change #E ≤ #O at hEO
    have hE4 : #E = 2 ∨ #E = 3 ∨ #E = 4 := by omega
    rcases hE4 with h | h | h
    · exact ⟨h, by omega⟩
    · exfalso; have ho : #O = 5 := by omega
      rw [h, ho] at hP_ev_card; omega
    · exfalso; have ho : #O = 4 := by omega
      rw [h, ho] at hP_ev_card; omega
  let D_ev := P_ev.image fun p => p.1 - p.2
  have hinj_diff : Set.InjOn (fun p : ZMod 242 × ZMod 242 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hDev32 : #D_ev = 32 := by
    rw [Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _)), hP_ev_card, hE2_O6.1, hE2_O6.2]
  let S : Finset (ZMod 121) := D_ev.image fun d => ((d.val / 2 : ℕ) : ZMod 121)
  have hhalve_inj : Set.InjOn (fun d : ZMod 242 => ((d.val / 2 : ℕ) : ZMod 121)) (D_ev : Set (ZMod 242)) := by
    intro x hx y hy heq
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨px, hpx, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨py, hpy, rfl⟩
    exact halve_even_inj (M := 121) (by omega) (Finset.mem_filter.1 hpx).2 (Finset.mem_filter.1 hpy).2 heq
  have hS_card : #S = 32 := by rw [Finset.card_image_of_injOn hhalve_inj, hDev32]
  have hS_nz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
    have hd0 : p.1 - p.2 = 0 := halve_even_inj (M := 121) (by omega) (Finset.mem_filter.1 hp).2 (by simp) (by simpa using hx0)
    exact (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).2.2 (sub_eq_zero.1 hd0)
  have hS_neg : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
    have hpe := (Finset.mem_filter.1 hp).2
    rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1 with ⟨p1, p2, hne⟩
    have hneg_mem : -(p.1 - p.2) ∈ D_ev := by
      refine Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩, by ring⟩
      dsimp only; rw [val_sub_mod_two (by omega) (by omega)] at hpe; rw [val_sub_mod_two (by omega) (by omega)]; omega
    rw [← halve_even_neg (M := 121) (by omega) hpe]
    exact Finset.mem_image_of_mem _ hneg_mem
  have hS_exits_le2 : #(S.filter fun x => 2 * x ∉ S) ≤ 2 := by
    have hsub : (S.filter fun x => 2 * x ∉ S) ⊆ U_ord.image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 121) := by
      intro x hx
      rcases Finset.mem_filter.1 hx with ⟨hxS, h2not⟩
      rcases Finset.mem_image.1 hxS with ⟨d, hd, rfl⟩
      rcases Finset.mem_image.1 hd with ⟨p, hp, rfl⟩
      have hpo := (Finset.mem_filter.1 hp).1
      have hpe := (Finset.mem_filter.1 hp).2
      refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpo, ?_⟩, rfl⟩
      rintro ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      have huv_ev : (u - v).val % 2 = 0 := by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _
      have h2in : 2 * (p.1 - p.2) ∈ D_ev :=
        Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, huv_ev⟩, huv.symm⟩
      apply h2not
      rw [← halve_even_mul2 (M := 121) (by omega) hpe]
      exact Finset.mem_image_of_mem _ h2in
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hU_le2)
  let cU : ZMod 55 → Bool := fun i => decide ((2 : ZMod 121) ^ i.val ∈ S)
  let cM : ZMod 5 → Bool := fun j => decide (11 * (2 : ZMod 121) ^ j.val ∈ S)
  let TU := Finset.univ.filter fun i : ZMod 55 => cU i = true
  let TM := Finset.univ.filter fun j : ZMod 5 => cM j = true
  let ExU := Finset.univ.filter fun i : ZMod 55 => cU i = true ∧ cU (i + 1) = false
  let ExM := Finset.univ.filter fun j : ZMod 5 => cM j = true ∧ cM (j + 1) = false
  have hS_decomp : #S = 2 * #TU + 2 * #TM := by
    let SU1 := TU.image fun i => (2 : ZMod 121) ^ i.val
    let SU2 := TU.image fun i => -((2 : ZMod 121) ^ i.val)
    let SM1 := TM.image fun j => 11 * (2 : ZMod 121) ^ j.val
    let SM2 := TM.image fun j => -(11 * (2 : ZMod 121) ^ j.val)
    have hcov : S = (SU1 ∪ SU2) ∪ (SM1 ∪ SM2) := by
      ext x
      simp only [Finset.mem_union, SU1, SU2, SM1, SM2, TU, TM, cU, cM, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · intro hx
        by_cases h11 : x.val % 11 = 0
        · right
          rcases zmod121_11Z_repr x (hS_nz x hx) h11 with ⟨j, rfl | rfl⟩
          · left; exact ⟨j, hx, rfl⟩
          · right; exact ⟨j, by simpa using hS_neg _ hx, rfl⟩
        · left
          rcases zmod121_unit_repr x h11 with ⟨i, rfl | rfl⟩
          · left; exact ⟨i, hx, rfl⟩
          · right; exact ⟨i, by simpa using hS_neg _ hx, rfl⟩
      · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
        · exact hi
        · exact hS_neg _ hi
        · exact hj
        · exact hS_neg _ hj
    have hdU : Disjoint SU1 SU2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod121_unit_inj i j).2 heq.symm
    have hdM : Disjoint SM1 SM2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod121_11Z_inj i j).2 heq.symm
    have hdUM : Disjoint (SU1 ∪ SU2) (SM1 ∪ SM2) := Finset.disjoint_left.2 fun x h1 h2 => by
      have hnz : x.val % 11 ≠ 0 := by
        rcases Finset.mem_union.1 h1 with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        · exact (zmod121_ne11_unit i).1
        · exact (zmod121_ne11_unit i).2
      have hz : x.val % 11 = 0 := by
        rcases Finset.mem_union.1 h2 with h | h <;> rcases Finset.mem_image.1 h with ⟨j, _, rfl⟩
        · exact (zmod121_eq11_11Z j).1
        · exact (zmod121_eq11_11Z j).2
      exact hnz hz
    rw [hcov, Finset.card_union_of_disjoint hdUM, Finset.card_union_of_disjoint hdU, Finset.card_union_of_disjoint hdM,
      Finset.card_image_of_injective _ (fun i j h => (zmod121_unit_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_unit_inj i j).1 (neg_injective h)),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_11Z_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_11Z_inj i j).1 (neg_injective h))]
    ring
  have hEx_sum : 2 * #ExU + 2 * #ExM ≤ 2 := by
    let EU1 := ExU.image fun i => (2 : ZMod 121) ^ i.val
    let EU2 := ExU.image fun i => -((2 : ZMod 121) ^ i.val)
    let EM1 := ExM.image fun j => 11 * (2 : ZMod 121) ^ j.val
    let EM2 := ExM.image fun j => -(11 * (2 : ZMod 121) ^ j.val)
    have hsub : (EU1 ∪ EU2) ∪ (EM1 ∪ EM2) ⊆ S.filter fun x => 2 * x ∉ S := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · rcases Finset.mem_union.1 h with h | h <;> rcases Finset.mem_image.1 h with ⟨i, hi, rfl⟩
        · have hi' := (Finset.mem_filter.1 hi).2
          have ht : (2 : ZMod 121) ^ i.val ∈ S := of_decide_eq_true hi'.1
          have hf : (2 : ZMod 121) ^ (i + 1).val ∉ S := of_decide_eq_false hi'.2
          refine Finset.mem_filter.2 ⟨ht, fun h2 => ?_⟩
          rcases zmod121_mul2_pow i with heq | heq
          · rw [heq] at h2; exact hf h2
          · rw [heq] at h2; exact hf (by simpa using hS_neg _ h2)
        · have hi' := (Finset.mem_filter.1 hi).2
          have ht : (2 : ZMod 121) ^ i.val ∈ S := of_decide_eq_true hi'.1
          have hf : (2 : ZMod 121) ^ (i + 1).val ∉ S := of_decide_eq_false hi'.2
          refine Finset.mem_filter.2 ⟨hS_neg _ ht, fun h2 => ?_⟩
          have h2' : 2 * (2 : ZMod 121) ^ i.val ∈ S := by
            have := hS_neg _ h2; simpa [mul_neg] using this
          rcases zmod121_mul2_pow i with heq | heq
          · rw [heq] at h2'; exact hf h2'
          · rw [heq] at h2'; exact hf (by simpa using hS_neg _ h2')
      · rcases Finset.mem_union.1 h with h | h <;> rcases Finset.mem_image.1 h with ⟨j, hj, rfl⟩
        · have hj' := (Finset.mem_filter.1 hj).2
          have ht : 11 * (2 : ZMod 121) ^ j.val ∈ S := of_decide_eq_true hj'.1
          have hf : 11 * (2 : ZMod 121) ^ (j + 1).val ∉ S := of_decide_eq_false hj'.2
          refine Finset.mem_filter.2 ⟨ht, fun h2 => ?_⟩
          rcases zmod121_11Z_mul2 j with heq | heq
          · rw [heq] at h2; exact hf h2
          · rw [heq] at h2; exact hf (by simpa using hS_neg _ h2)
        · have hj' := (Finset.mem_filter.1 hj).2
          have ht : 11 * (2 : ZMod 121) ^ j.val ∈ S := of_decide_eq_true hj'.1
          have hf : 11 * (2 : ZMod 121) ^ (j + 1).val ∉ S := of_decide_eq_false hj'.2
          refine Finset.mem_filter.2 ⟨hS_neg _ ht, fun h2 => ?_⟩
          have h2' : 2 * (11 * (2 : ZMod 121) ^ j.val) ∈ S := by
            have := hS_neg _ h2; simpa [mul_neg] using this
          rcases zmod121_11Z_mul2 j with heq | heq
          · rw [heq] at h2'; exact hf h2'
          · rw [heq] at h2'; exact hf (by simpa using hS_neg _ h2')
    have hdU : Disjoint EU1 EU2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod121_unit_inj i j).2 heq.symm
    have hdM : Disjoint EM1 EM2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod121_11Z_inj i j).2 heq.symm
    have hdUM : Disjoint (EU1 ∪ EU2) (EM1 ∪ EM2) := Finset.disjoint_left.2 fun x h1 h2 => by
      have hnz : x.val % 11 ≠ 0 := by
        rcases Finset.mem_union.1 h1 with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        · exact (zmod121_ne11_unit i).1
        · exact (zmod121_ne11_unit i).2
      have hz : x.val % 11 = 0 := by
        rcases Finset.mem_union.1 h2 with h | h <;> rcases Finset.mem_image.1 h with ⟨j, _, rfl⟩
        · exact (zmod121_eq11_11Z j).1
        · exact (zmod121_eq11_11Z j).2
      exact hnz hz
    have hc := (Finset.card_le_card hsub).trans hS_exits_le2
    rw [Finset.card_union_of_disjoint hdUM, Finset.card_union_of_disjoint hdU, Finset.card_union_of_disjoint hdM,
      Finset.card_image_of_injective _ (fun i j h => (zmod121_unit_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_unit_inj i j).1 (neg_injective h)),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_11Z_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod121_11Z_inj i j).1 (neg_injective h))] at hc
    omega
  have hTM_le5 : #TM ≤ 5 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hExU_ne0 : #ExU ≠ 0 := by
    intro h0
    rcases card_of_zero_exits cU h0 with h | h <;> (change #TU = _ at h; omega)
  have hExM_0 : #ExM = 0 := by omega
  have hTM_05 : #TM = 0 ∨ #TM = 5 := card_of_zero_exits cM hExM_0
  have hTU_pos : 0 < #TU := by omega
  have hTU_lt55 : #TU < 55 := by omega
  obtain ⟨r0, hr0⟩ := arc_of_period cU hTU_pos hTU_lt55 (by change #ExU ≤ 1; omega)
  let u : ZMod 121 := (2 : ZMod 121) ^ (110 - r0.val % 110)
  have hu_inj : Function.Injective (fun x : ZMod 121 => u * x) := by
    intro x y h
    have h1 := congrArg ((2 : ZMod 121) ^ r0.val * ·) h
    simp only [u, ← mul_assoc, zmod121_unit_mul_inv, one_mul] at h1
    exact h1
  let B : Finset (ZMod 121) := O.image fun a => u * ((a.val / 2 : ℕ) : ZMod 121)
  have hB_card : #B = 6 := by
    rw [Finset.card_image_of_injOn, hE2_O6.2]
    intro x hx y hy heq
    exact odd_parity_proj_inj (M := 121) (by omega)
      (by rw [(Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2, (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2])
      (hu_inj heq)
  have hB_diff_inj : ∀ x1 ∈ B, ∀ y1 ∈ B, x1 ≠ y1 → ∀ x2 ∈ B, ∀ y2 ∈ B, x2 ≠ y2 →
      x1 - y1 = x2 - y2 → x1 = x2 ∧ y1 = y2 := by
    intro x1 hx1 y1 hy1 hne1 x2 hx2 y2 hy2 hne2 heq
    rcases Finset.mem_image.1 hx1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.1 hy1 with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨b2, hb2, rfl⟩
    have h1 : ((a1.val / 2 : ℕ) : ZMod 121) - ((b1.val / 2 : ℕ) : ZMod 121) =
              ((a2.val / 2 : ℕ) : ZMod 121) - ((b2.val / 2 : ℕ) : ZMod 121) :=
      hu_inj (by linear_combination heq)
    rw [← odd_parity_proj_diff (M := 121) (by omega) (by rw [(Finset.mem_filter.1 ha1).2, (Finset.mem_filter.1 hb1).2]),
        ← odd_parity_proj_diff (M := 121) (by omega) (by rw [(Finset.mem_filter.1 ha2).2, (Finset.mem_filter.1 hb2).2])] at h1
    have hdiff_eq : a1 - b1 = a2 - b2 := halve_even_inj (M := 121) (by omega)
      (by rw [val_sub_mod_two (by omega) (by omega)]; have := (Finset.mem_filter.1 ha1).2; have := (Finset.mem_filter.1 hb1).2; omega)
      (by rw [val_sub_mod_two (by omega) (by omega)]; have := (Finset.mem_filter.1 ha2).2; have := (Finset.mem_filter.1 hb2).2; omega) h1
    have hab1 : a1 ≠ b1 := fun h => hne1 (by rw [h])
    have hu := uniq_diff_of_inj hv hinj (Finset.mem_filter.1 ha1).1 (Finset.mem_filter.1 hb1).1
      (Finset.mem_filter.1 ha2).1 (Finset.mem_filter.1 hb2).1 hab1 hdiff_eq
    exact ⟨by rw [hu.1], by rw [hu.2]⟩
  have hB_diff_in_uS : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ d ∈ S, x - y = u * d := by
    intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hev : (a - b).val % 2 = 0 := by
      rw [val_sub_mod_two (by omega) (by omega)]; have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega
    refine ⟨(((a - b).val / 2 : ℕ) : ZMod 121),
      Finset.mem_image.2 ⟨a - b, Finset.mem_image.2 ⟨(a, b),
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1, hab⟩, hev⟩, rfl⟩, rfl⟩, ?_⟩
    rw [odd_parity_proj_diff (M := 121) (by omega) (by rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2])]
    ring
  rcases hTM_05 with hTM0 | hTM5
  · have hTU16 : #TU = 16 := by omega
    apply no_sidon_of_check (M := 121) (by omega) S242_arc16 S242_arc16_sorted 6 (by omega)
      S242_arc16_noSidon6 B hB_card ?_ hB_diff_inj
    intro x hx y hy hne
    rcases hB_diff_in_uS x hx y hy hne with ⟨d, hdS, hxy⟩
    rw [hxy]
    have hd11 : d.val % 11 ≠ 0 := by
      intro h11
      rcases zmod121_11Z_repr d (hS_nz d hdS) h11 with ⟨j, rfl | rfl⟩
      · have : 0 < #TM := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hdS⟩⟩; omega
      · have : 0 < #TM := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true (by simpa using hS_neg _ hdS)⟩⟩; omega
    rcases zmod121_unit_repr d hd11 with ⟨i, rfl | rfl⟩
    · have hi : cU i = true := decide_eq_true hdS
      rcases (hr0 i).1 hi with ⟨m, hm, rfl⟩
      rw [hTU16] at hm
      rcases zmod121_unit_mul_pow_cancel r0 m with h | h
      · rw [h]; exact (zmod121_arc16_mem m hm).1
      · rw [h]; exact (zmod121_arc16_mem m hm).2
    · have hi : cU i = true := decide_eq_true (by simpa using hS_neg _ hdS)
      rcases (hr0 i).1 hi with ⟨m, hm, rfl⟩
      rw [hTU16] at hm
      rw [mul_neg]
      rcases zmod121_unit_mul_pow_cancel r0 m with h | h
      · rw [h]; exact (zmod121_arc16_mem m hm).2
      · rw [h, neg_neg]; exact (zmod121_arc16_mem m hm).1
  · have hTU11 : #TU = 11 := by omega
    apply no_sidon_of_check (M := 121) (by omega) S242_arc11_11Z S242_arc11_11Z_sorted 6 (by omega)
      S242_arc11_11Z_noSidon6 B hB_card ?_ hB_diff_inj
    intro x hx y hy hne
    rcases hB_diff_in_uS x hx y hy hne with ⟨d, hdS, hxy⟩
    rw [hxy]
    by_cases hd11 : d.val % 11 = 0
    · have hud_nz : u * d ≠ 0 := fun h => hS_nz d hdS (hu_inj (by simpa using h))
      exact zmod121_arc11_11Z_mem.2 (u * d) hud_nz (zmod121_mul_eq11 u d hd11)
    · rcases zmod121_unit_repr d hd11 with ⟨i, rfl | rfl⟩
      · have hi : cU i = true := decide_eq_true hdS
        rcases (hr0 i).1 hi with ⟨m, hm, rfl⟩
        rw [hTU11] at hm
        rcases zmod121_unit_mul_pow_cancel r0 m with h | h
        · rw [h]; exact (zmod121_arc11_11Z_mem.1 m hm).1
        · rw [h]; exact (zmod121_arc11_11Z_mem.1 m hm).2
      · have hi : cU i = true := decide_eq_true (by simpa using hS_neg _ hdS)
        rcases (hr0 i).1 hi with ⟨m, hm, rfl⟩
        rw [hTU11] at hm
        rw [mul_neg]
        rcases zmod121_unit_mul_pow_cancel r0 m with h | h
        · rw [h]; exact (zmod121_arc11_11Z_mem.1 m hm).2
        · rw [h, neg_neg]; exact (zmod121_arc11_11Z_mem.1 m hm).1

end Endgame242

section Endgame244

private def S244_arc8 : List Nat := [1, 2, 3, 4, 6, 8, 16, 29, 32, 45, 53, 55, 57, 58, 59, 60]
private def S244_arc10 : List Nat := [1, 2, 3, 4, 6, 8, 12, 16, 24, 29, 32, 37, 45, 49, 53, 55, 57, 58, 59, 60]

private def S244_arc9_plus (k : Nat) : List Nat :=
  let base := (List.range 9).flatMap fun m =>
    let v := (2 ^ m) % 61
    [v, (61 - v) % 61]
  let ek := (2 ^ k) % 61
  let ext := ek :: (61 - ek) % 61 :: base
  (List.range 61).filter fun x => ext.contains x

private lemma S244_arc8_sorted : S244_arc8.Pairwise (· < ·) := by decide +kernel
private lemma S244_arc10_sorted : S244_arc10.Pairwise (· < ·) := by decide +kernel
private lemma S244_arc8_noSidon4 : checkNoSidon 61 S244_arc8 4 = true := by decide +kernel
private lemma S244_arc10_noSidon5 : checkNoSidon 61 S244_arc10 5 = true := by decide +kernel
private lemma S244_arc9_plus_sorted : ∀ k < 30, (S244_arc9_plus k).Pairwise (· < ·) := by decide +kernel
private lemma S244_arc9_plus_noSidon5 : ∀ k < 30, checkNoSidon 61 (S244_arc9_plus k) 5 = true := by decide +kernel

private lemma zmod61_pow2_30 : (2 : ZMod 61) ^ 30 = -1 := by decide +kernel
private lemma zmod61_pow2_60 : (2 : ZMod 61) ^ 60 = 1 := by decide +kernel

private lemma zmod61_repr :
    ∀ x : ZMod 61, x ≠ 0 → ∃ i : ZMod 30, x = (2 : ZMod 61) ^ i.val ∨ x = -((2 : ZMod 61) ^ i.val) := by
  decide +kernel

private lemma zmod61_inj :
    ∀ i j : ZMod 30,
      ((2 : ZMod 61) ^ i.val = (2 : ZMod 61) ^ j.val → i = j) ∧
      ((2 : ZMod 61) ^ i.val ≠ -((2 : ZMod 61) ^ j.val)) := by
  decide +kernel

private lemma zmod61_mul2_pow (i : ZMod 30) :
    (2 : ZMod 61) * (2 : ZMod 61) ^ i.val = (2 : ZMod 61) ^ (i + 1).val ∨
    (2 : ZMod 61) * (2 : ZMod 61) ^ i.val = -((2 : ZMod 61) ^ (i + 1).val) := by
  revert i; decide +kernel

private lemma zmod61_arc8_mem :
    ∀ m < 8, (((2 : ZMod 61) ^ m).val ∈ S244_arc8) ∧ ((-((2 : ZMod 61) ^ m)).val ∈ S244_arc8) := by
  decide +kernel

private lemma zmod61_arc10_mem :
    ∀ m < 10, (((2 : ZMod 61) ^ m).val ∈ S244_arc10) ∧ ((-((2 : ZMod 61) ^ m)).val ∈ S244_arc10) := by
  decide +kernel

private lemma zmod61_arc9_plus_mem :
    ∀ k < 30,
      (∀ m < 9, (((2 : ZMod 61) ^ m).val ∈ S244_arc9_plus k) ∧ ((-((2 : ZMod 61) ^ m)).val ∈ S244_arc9_plus k)) ∧
      (((2 : ZMod 61) ^ k).val ∈ S244_arc9_plus k) ∧ ((-((2 : ZMod 61) ^ k)).val ∈ S244_arc9_plus k) := by
  decide +kernel

private lemma zmod61_unit_mul_inv (k : ℕ) :
    (2 : ZMod 61) ^ k * (2 : ZMod 61) ^ (60 - k % 60) = 1 := by
  have hk : k % 60 < 60 := Nat.mod_lt k (by omega)
  have h1 : (2 : ZMod 61) ^ k = (2 : ZMod 61) ^ (k % 60) := by
    conv_lhs => rw [← Nat.div_add_mod k 60, pow_add, pow_mul, zmod61_pow2_60, one_pow, one_mul]
  rw [h1, ← pow_add, Nat.add_sub_of_le (le_of_lt hk), zmod61_pow2_60]

private lemma zmod61_unit_mul_pow_cancel (r0 : ZMod 30) (m : ℕ) :
    (2 : ZMod 61) ^ (60 - r0.val % 60) * (2 : ZMod 61) ^ (r0 + (m : ZMod 30)).val = (2 : ZMod 61) ^ m ∨
    (2 : ZMod 61) ^ (60 - r0.val % 60) * (2 : ZMod 61) ^ (r0 + (m : ZMod 30)).val = -((2 : ZMod 61) ^ m) := by
  have h1 : ∀ a b : ZMod 30,
      (2 : ZMod 61) ^ (60 - a.val % 60) * (2 : ZMod 61) ^ (a + b).val = (2 : ZMod 61) ^ b.val ∨
      (2 : ZMod 61) ^ (60 - a.val % 60) * (2 : ZMod 61) ^ (a + b).val = -((2 : ZMod 61) ^ b.val) := by
    decide +kernel
  have h2 : ∀ k : ℕ, (2 : ZMod 61) ^ (k : ZMod 30).val = (2 : ZMod 61) ^ k ∨
      (2 : ZMod 61) ^ (k : ZMod 30).val = -((2 : ZMod 61) ^ k) := by
    intro k
    rw [ZMod.val_natCast]
    rcases Nat.even_or_odd (k / 30) with ⟨t, ht⟩ | ⟨t, ht⟩
    · left
      conv_rhs => rw [← Nat.div_add_mod k 30, ht, show 30 * (t + t) = 30 * 2 * t by ring, pow_add, pow_mul, pow_mul, zmod61_pow2_30]
      norm_num
    · right
      conv_rhs => rw [← Nat.div_add_mod k 30, ht, show 30 * (2 * t + 1) = 30 * 2 * t + 30 by ring, pow_add, pow_add, pow_mul, pow_mul, zmod61_pow2_30]
      norm_num
  rcases h1 r0 (m : ZMod 30) with h | h <;> rcases h2 m with h' | h'
  · left; rw [h, h']
  · right; rw [h, h']
  · right; rw [h, h']
  · left; rw [h, h', neg_neg]

private lemma mod4_sub_244 (x y : ZMod 244) : (x - y).val % 4 = (x.val + 4 - y.val % 4) % 4 := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hy0]
    have h1 : (x.val + (244 - y.val)) % 244 % 4 = (x.val + (244 - y.val)) % 4 := by omega
    rw [h1]; omega

private lemma mul2_m4_244 (x : ZMod 244) : (2 * x).val % 4 = (2 * (x.val % 4)) % 4 := by
  revert x; decide +kernel

private lemma mul2_inj_m4_244 (x y : ZMod 244) (hm : x.val % 4 = y.val % 4)
    (heq : 2 * x = 2 * y) : x = y := by
  revert x y; decide +kernel

private lemma q4_odd_244 (x : ZMod 244) (h4 : 2 * (2 * x) = 0) (h2 : 2 * x ≠ 0) :
    x.val % 2 = 1 := by
  revert x; decide +kernel

private lemma two_mul_eq_zero_244 (z : ZMod 244) (h : 2 * z = 0) : z = 0 ∨ z = 122 := by
  revert z; decide +kernel

private lemma div4_inj_244 (x y : ZMod 244) (hm : x.val % 4 = y.val % 4)
    (heq : ((x.val / 4 : ℕ) : ZMod 61) = ((y.val / 4 : ℕ) : ZMod 61)) : x = y := by
  revert x y; decide +kernel

private lemma div4_diff_244 (x y : ZMod 244) (hm : x.val % 4 = y.val % 4) :
    (((x - y).val / 4 : ℕ) : ZMod 61) = ((x.val / 4 : ℕ) : ZMod 61) - ((y.val / 4 : ℕ) : ZMod 61) := by
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (ZMod.val_injective _ (by simpa using h))
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hy0]
    by_cases hle : y.val ≤ x.val
    · have h1 : (x.val + (244 - y.val)) % 244 = x.val - y.val := by
        have : x.val + (244 - y.val) = 244 + (x.val - y.val) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show (x.val - y.val) / 4 = x.val / 4 - y.val / 4 by omega, Nat.cast_sub (by omega)]
    · have h1 : (x.val + (244 - y.val)) % 244 = x.val + (244 - y.val) := Nat.mod_eq_of_lt (by omega)
      rw [h1, show (x.val + (244 - y.val)) / 4 = x.val / 4 + 61 - y.val / 4 by omega]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma div4_neg_244 (x : ZMod 244) (hm : x.val % 4 = 0) :
    (((-x).val / 4 : ℕ) : ZMod 61) = -((x.val / 4 : ℕ) : ZMod 61) := by
  revert x; decide +kernel

private lemma div4_mul2_244 (x : ZMod 244) (hm : x.val % 4 = 0) :
    (((2 * x).val / 4 : ℕ) : ZMod 61) = 2 * ((x.val / 4 : ℕ) : ZMod 61) := by
  revert x; decide +kernel

private lemma mul2_2to1_244 {A : Finset (ZMod 244)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 244)))
    (S T : Finset (ZMod 244 × ZMod 244))
    (hS : S ⊆ A.offDiag) (hT : T ⊆ A.offDiag)
    (hmap : ∀ p ∈ S, ∃ q ∈ T, 2 * (p.1 - p.2) = q.1 - q.2) : #S ≤ 2 * #T := by
  classical
  let D_S := S.image fun p => p.1 - p.2
  let D_T := T.image fun p => p.1 - p.2
  have hinj_diff : Set.InjOn (fun p : ZMod 244 × ZMod 244 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hSc : #D_S = #S := Finset.card_image_of_injOn (hinj_diff.mono hS)
  have hTc : #D_T = #T := Finset.card_image_of_injOn (hinj_diff.mono hT)
  have hsub : D_S ⊆ D_T.biUnion fun y => D_S.filter fun x => 2 * x = y := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases hmap p hp with ⟨q, hq, hpq⟩
    exact Finset.mem_biUnion.2 ⟨q.1 - q.2, Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.2 ⟨hx, hpq⟩⟩
  have hfib : ∀ y ∈ D_T, #(D_S.filter fun x => 2 * x = y) ≤ 2 := by
    intro y _
    rcases (D_S.filter fun x => 2 * x = y).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h]; simp
    · have hx0eq := (Finset.mem_filter.1 hx0).2
      have hsub2 : D_S.filter (fun x => 2 * x = y) ⊆ {x0, x0 + 122} := by
        intro x hx
        have hxe := (Finset.mem_filter.1 hx).2
        have hz : 2 * (x - x0) = 0 := by linear_combination hxe - hx0eq
        rcases two_mul_eq_zero_244 (x - x0) hz with h0 | h122
        · simp [sub_eq_zero.1 h0]
        · simp [show x = x0 + 122 by linear_combination h122]
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc #S = #D_S := hSc.symm
    _ ≤ #(D_T.biUnion fun y => D_S.filter fun x => 2 * x = y) := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ D_T, #(D_S.filter fun x => 2 * x = y) := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ D_T, 2 := Finset.sum_le_sum hfib
    _ = 2 * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hTc]

private lemma no_sidon_mod4_244 {A : Finset (ZMod 244)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 244)))
    (C : Finset (ZMod 244)) (hCA : C ⊆ A) (r : ℕ) (hCr : ∀ x ∈ C, x.val % 4 = r)
    (k : ℕ) (hk : 1 ≤ k) (hCk : #C = k)
    (r0 : ZMod 30) (L : List Nat) (hL_sorted : L.Pairwise (· < ·)) (hchk : checkNoSidon 61 L k = true)
    (hdiff_in : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ((2 : ZMod 61) ^ (60 - r0.val % 60) * (((x - y).val / 4 : ℕ) : ZMod 61)).val ∈ L) : False := by
  classical
  let u : ZMod 61 := (2 : ZMod 61) ^ (60 - r0.val % 60)
  have hu_inj : Function.Injective (fun x : ZMod 61 => u * x) := by
    intro x y h
    have h1 := congrArg ((2 : ZMod 61) ^ r0.val * ·) h
    simp only [u, ← mul_assoc, zmod61_unit_mul_inv, one_mul] at h1
    exact h1
  let B : Finset (ZMod 61) := C.image fun a => u * ((a.val / 4 : ℕ) : ZMod 61)
  have hB_card : #B = k := by
    rw [Finset.card_image_of_injOn, hCk]
    intro x hx y hy heq
    exact div4_inj_244 x y (by rw [hCr x (Finset.mem_coe.1 hx), hCr y (Finset.mem_coe.1 hy)]) (hu_inj heq)
  apply no_sidon_of_check (M := 61) (by omega) L hL_sorted k hk hchk B hB_card
  · intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    have heq : u * ((a.val / 4 : ℕ) : ZMod 61) - u * ((b.val / 4 : ℕ) : ZMod 61) =
        u * (((a - b).val / 4 : ℕ) : ZMod 61) := by
      rw [div4_diff_244 a b (by rw [hCr a ha, hCr b hb])]; ring
    rw [heq]; exact hdiff_in a ha b hb hab
  · intro x1 hx1 y1 hy1 hne1 x2 hx2 y2 hy2 hne2 heq
    rcases Finset.mem_image.1 hx1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.1 hy1 with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨b2, hb2, rfl⟩
    have h1 : ((a1.val / 4 : ℕ) : ZMod 61) - ((b1.val / 4 : ℕ) : ZMod 61) =
              ((a2.val / 4 : ℕ) : ZMod 61) - ((b2.val / 4 : ℕ) : ZMod 61) :=
      hu_inj (by linear_combination heq)
    rw [← div4_diff_244 a1 b1 (by rw [hCr a1 ha1, hCr b1 hb1]),
        ← div4_diff_244 a2 b2 (by rw [hCr a2 ha2, hCr b2 hb2])] at h1
    have hm1 : (a1 - b1).val % 4 = 0 := by have := mod4_sub_244 a1 b1; have := hCr a1 ha1; have := hCr b1 hb1; omega
    have hm2 : (a2 - b2).val % 4 = 0 := by have := mod4_sub_244 a2 b2; have := hCr a2 ha2; have := hCr b2 hb2; omega
    have hdiff_eq : a1 - b1 = a2 - b2 := div4_inj_244 _ _ (by rw [hm1, hm2]) h1
    have hu := uniq_diff_of_inj hv hinj (hCA ha1) (hCA hb1) (hCA ha2) (hCA hb2) (fun h => hne1 (by rw [h])) hdiff_eq
    exact ⟨by rw [hu.1], by rw [hu.2]⟩

private lemma mod4_cases_244 {c0 c1 c2 c3 e o u0 u2 uodd q4 : ℕ}
    (heo : e + o = 8) (he2 : 2 ≤ e) (he_le : e ≤ o)
    (he : c0 + c2 = e) (ho : c1 + c3 = o)
    (hq4_le : q4 ≤ 2) (hq4_ev : q4 = 0 ∨ q4 = 2)
    (hM : 4 * (u0 + u2 + uodd) ≤ 18 + 3 * q4)
    (hu0_lb : 0 < c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) + c3 * (c3 - 1) → 2 ≤ u0)
    (hu2_lb : 2 * (c0 * c2 + c1 * c3) ≤ c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) + c3 * (c3 - 1) + u2)
    (huodd_q4 : q4 ≤ uodd)
    (huodd_lb : 2 * e * o ≤ 4 * (c0 * c2 + c1 * c3) + uodd) :
    (c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) + c3 * (c3 - 1) = 22 ∧ 2 * (c0 * c2 + c1 * c3) = 10 ∧ 2 * e * o = 24) ∨
    (c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) + c3 * (c3 - 1) = 20 ∧ 2 * (c0 * c2 + c1 * c3) = 12 ∧ 2 * e * o = 24 ∧ (c1 = 5 ∨ c3 = 5)) ∨
    (c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) + c3 * (c3 - 1) = 16 ∧ 2 * (c0 * c2 + c1 * c3) = 16 ∧ 2 * e * o = 24 ∧ (c1 = 4 ∨ c3 = 4)) := by
  have he_v : e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases he_v with rfl | rfl | rfl
  · have ho6 : o = 6 := by omega
    subst ho6
    have hc0 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
    have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 ∨ c1 = 6 := by omega
    have hc2 : c2 = 2 - c0 := by omega
    have hc3 : c3 = 6 - c1 := by omega
    subst hc2; subst hc3
    rcases hc0 with rfl | rfl | rfl <;> rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (left; omega)
      | (right; left; omega)
      | (right; right; omega)
      | (have := hu0_lb (by omega); omega)
  · have ho5 : o = 5 := by omega
    subst ho5
    have hc0 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3 := by omega
    have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 := by omega
    have hc2 : c2 = 3 - c0 := by omega
    have hc3 : c3 = 5 - c1 := by omega
    subst hc2; subst hc3
    rcases hc0 with rfl | rfl | rfl | rfl <;> rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (have := hu0_lb (by omega); omega)
  · have ho4 : o = 4 := by omega
    subst ho4
    have hc0 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3 ∨ c0 = 4 := by omega
    have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 := by omega
    have hc2 : c2 = 4 - c0 := by omega
    have hc3 : c3 = 4 - c1 := by omega
    subst hc2; subst hc3
    rcases hc0 with rfl | rfl | rfl | rfl | rfl <;> rcases hc1 with rfl | rfl | rfl | rfl | rfl
    all_goals (have := hu0_lb (by omega); omega)

private lemma no_valid_244 {A : Finset (ZMod 244)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 244)))
    (hA : #A = 8)
    (hE2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (hEO : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)) : False := by
  classical
  have hM := master_ineq_card8 (by omega) hv hinj hA
  have hQ4_le := card_Q4_le_two (by omega) hv hinj
  have hQ4_ev := card_Q4_even_of_valid (by omega : 0 < 244) (A := A)
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Dead_ord := A.offDiag.filter fun p =>
    (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
    ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let Q4 := A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0
  have hM' : 4 * #U_ord + #Dead_ord ≤ 18 + 3 * #Q4 := by
    change 714 + 4 * #U_ord + #Dead_ord ≤ 3 * 244 + 3 * #Q4 at hM; omega
  let C0 := A.filter fun a => a.val % 4 = 0
  let C1 := A.filter fun a => a.val % 4 = 1
  let C2 := A.filter fun a => a.val % 4 = 2
  let C3 := A.filter fun a => a.val % 4 = 3
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hsumEO : #E + #O = 8 := by rw [parity_card_sum, hA]
  have hE_split : #C0 + #C2 = #E := by
    have hu : C0 ∪ C2 = E := by
      ext a; simp only [C0, C2, E, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;> exact ⟨ha, by omega⟩
      · rcases h with ⟨ha, hm⟩; by_cases h4 : a.val % 4 = 0
        · left; exact ⟨ha, h4⟩
        · right; exact ⟨ha, by omega⟩
    have hd : Disjoint C0 C2 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hO_split : #C1 + #C3 = #O := by
    have hu : C1 ∪ C3 = O := by
      ext a; simp only [C1, C3, O, Finset.mem_union, Finset.mem_filter]
      constructor <;> intro h
      · rcases h with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;> exact ⟨ha, by omega⟩
      · rcases h with ⟨ha, hm⟩; by_cases h4 : a.val % 4 = 1
        · left; exact ⟨ha, h4⟩
        · right; exact ⟨ha, by omega⟩
    have hd : Disjoint C1 C3 := Finset.disjoint_left.2 fun a h1 h2 => by
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    rw [← Finset.card_union_of_disjoint hd, hu]
  let P0 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 0
  let P2 := A.offDiag.filter fun p => (p.1 - p.2).val % 4 = 2
  let Podd := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hP0_card : #P0 = #C0 * (#C0 - 1) + #C1 * (#C1 - 1) + #C2 * (#C2 - 1) + #C3 * (#C3 - 1) := by
    have hu : P0 = (C0.offDiag ∪ C1.offDiag) ∪ (C2.offDiag ∪ C3.offDiag) := by
      ext ⟨x, y⟩
      simp only [P0, C0, C1, C2, C3, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
      have hm := mod4_sub_244 x y
      constructor
      · rintro ⟨⟨hx, hy, hne⟩, h0⟩
        have h4 : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
        rcases h4 with h | h | h | h
        · exact Or.inl (Or.inl ⟨⟨hx, h⟩, ⟨hy, by omega⟩, hne⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, h⟩, ⟨hy, by omega⟩, hne⟩)
        · exact Or.inr (Or.inl ⟨⟨hx, h⟩, ⟨hy, by omega⟩, hne⟩)
        · exact Or.inr (Or.inr ⟨⟨hx, h⟩, ⟨hy, by omega⟩, hne⟩)
      · rintro ((⟨⟨hx, h1⟩, ⟨hy, h2⟩, hne⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hne⟩) |
                (⟨⟨hx, h1⟩, ⟨hy, h2⟩, hne⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hne⟩)) <;>
        exact ⟨⟨hx, hy, hne⟩, by omega⟩
    have hd01 : Disjoint C0.offDiag C1.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    have hd23 : Disjoint C2.offDiag C3.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    have hd0123 : Disjoint (C0.offDiag ∪ C1.offDiag) (C2.offDiag ∪ C3.offDiag) :=
      Finset.disjoint_left.2 fun p h1 h2 => by
        have a : p.1.val % 4 < 2 := by
          rcases Finset.mem_union.1 h1 with h | h <;> have := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).2 <;> omega
        have b : 2 ≤ p.1.val % 4 := by
          rcases Finset.mem_union.1 h2 with h | h <;> have := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).2 <;> omega
        omega
    rw [hu, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd23,
      Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card]
    have hmul : ∀ n : ℕ, n * n - n = n * (n - 1) := fun n => by cases n <;> simp [Nat.mul_succ]
    rw [hmul #C0, hmul #C1, hmul #C2, hmul #C3]; ring
  have hP2_card : #P2 = 2 * (#C0 * #C2 + #C1 * #C3) := by
    have hu : P2 = ((C0 ×ˢ C2) ∪ (C2 ×ˢ C0)) ∪ ((C1 ×ˢ C3) ∪ (C3 ×ˢ C1)) := by
      ext ⟨x, y⟩
      simp only [P2, C0, C1, C2, C3, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      have hm := mod4_sub_244 x y
      constructor
      · rintro ⟨⟨hx, hy, _⟩, h2⟩
        have h4 : (x.val % 4 = 0 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 0) ∨
            (x.val % 4 = 1 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 1) := by omega
        rcases h4 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩)
        · exact Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩)
      · rintro ((⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩) | (⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩ | ⟨⟨hx, h1⟩, ⟨hy, h2'⟩⟩)) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by omega⟩
    have hd1 : Disjoint (C0 ×ˢ C2) (C2 ×ˢ C0) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    have hd2 : Disjoint (C1 ×ˢ C3) (C3 ×ˢ C1) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    have hd3 : Disjoint ((C0 ×ˢ C2) ∪ (C2 ×ˢ C0)) ((C1 ×ˢ C3) ∪ (C3 ×ˢ C1)) :=
      Finset.disjoint_left.2 fun p h1 h2 => by
        have a : p.1.val % 2 = 0 := by
          rcases Finset.mem_union.1 h1 with h | h <;> have := (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2 <;> omega
        have b : p.1.val % 2 = 1 := by
          rcases Finset.mem_union.1 h2 with h | h <;> have := (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2 <;> omega
        omega
    rw [hu, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]; ring
  have hPodd_card : #Podd = 2 * #E * #O := by
    have hu : Podd = (E ×ˢ O) ∪ (O ×ˢ E) := by
      ext ⟨x, y⟩
      simp only [Podd, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hy, _⟩, ho⟩
        rw [val_sub_mod_two (by omega) (by omega)] at ho
        rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
        rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
        · omega
        · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy1⟩⟩
        · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy0⟩⟩
        · omega
      · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy1⟩⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy0⟩⟩) <;>
        exact ⟨⟨hx, hy, fun h => by subst h; omega⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
    have hd : Disjoint (E ×ˢ O) (O ×ˢ E) := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2; omega
    rw [hu, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product]; ring
  let U0 := P0 ∩ U_ord
  let U2 := P2 ∩ U_ord
  let Uodd := Podd ∩ U_ord
  have hU_split : #U0 + #U2 + #Uodd = #U_ord := by
    have hu : (U0 ∪ U2) ∪ Uodd = U_ord := by
      ext p; simp only [U0, U2, Uodd, P0, P2, Podd, U_ord, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
      · intro h
        have hm : (p.1 - p.2).val % 4 = 0 ∨ (p.1 - p.2).val % 4 = 2 ∨ (p.1 - p.2).val % 2 = 1 := by omega
        rcases hm with hm | hm | hm
        · exact Or.inl (Or.inl ⟨⟨h.1, hm⟩, h⟩)
        · exact Or.inl (Or.inr ⟨⟨h.1, hm⟩, h⟩)
        · exact Or.inr ⟨⟨h.1, hm⟩, h⟩
    have hd02 : Disjoint U0 U2 := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2
      have b := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2; omega
    have hd02o : Disjoint (U0 ∪ U2) Uodd := Finset.disjoint_left.2 fun p h1 h2 => by
      have b := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2
      rcases Finset.mem_union.1 h1 with h | h <;> have a := (Finset.mem_filter.1 (Finset.mem_inter.1 h).1).2 <;> omega
    rw [← hu, Finset.card_union_of_disjoint hd02o, Finset.card_union_of_disjoint hd02]
  have hinj_diff : Set.InjOn (fun p : ZMod 244 × ZMod 244 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq
    exact Prod.ext h.1 h.2
  have hU2_lb : #P2 ≤ #P0 + #U2 := by
    let L2 := P2 \ U2
    have hsub : (L2.image fun p => 2 * (p.1 - p.2)) ⊆ P0.image fun p => p.1 - p.2 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_sdiff.1 hp with ⟨hp2, hnotU2⟩
      have hpo := (Finset.mem_filter.1 hp2).1
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot; exact hnotU2 (Finset.mem_inter.2 ⟨hp2, Finset.mem_filter.2 ⟨hpo, hnot⟩⟩)
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      have hm0 : (u - v).val % 4 = 0 := by
        have hm := mul2_m4_244 (p.1 - p.2); rw [huv] at hm; have := (Finset.mem_filter.1 hp2).2; omega
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, huv.symm⟩
    have hinjL2 : Set.InjOn (fun p : ZMod 244 × ZMod 244 => 2 * (p.1 - p.2)) (L2 : Set _) := by
      intro p hp q hq heq
      have hp2 := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
      have hq2 := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)).1
      have hd := mul2_inj_m4_244 _ _ (by rw [(Finset.mem_filter.1 hp2).2, (Finset.mem_filter.1 hq2).2]) heq
      exact hinj_diff (Finset.mem_filter.1 hp2).1 (Finset.mem_filter.1 hq2).1 hd
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjL2, Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _))] at hc
    have hs := Finset.card_sdiff_add_card_inter P2 U2
    have hi : P2 ∩ U2 = U2 := Finset.inter_eq_right.2 Finset.inter_subset_left
    rw [hi] at hs; change #L2 + #U2 = #P2 at hs; change #L2 ≤ #P0 at hc; omega
  have hQ4_sub_Uodd : Q4 ⊆ Uodd := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, h4⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    have h2ne : 2 * (p.1 - p.2) ≠ 0 := fun h => hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination h))
    have hodd := q4_odd_244 (p.1 - p.2) h4 h2ne
    refine Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hpo, hodd⟩, Finset.mem_filter.2 ⟨hpo, ?_⟩⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by subst h; rw [sub_self] at huv; exact h2ne huv
    exact huv_ne (mul_two_eq_of_inj hinj hu hv' (by linear_combination h4 - 2 * huv))
  have hQ4_le_Uodd : #Q4 ≤ #Uodd := Finset.card_le_card hQ4_sub_Uodd
  have hUodd_lb : #Podd ≤ 2 * #P2 + #Uodd := by
    let Lodd := Podd \ Uodd
    have hle : #Lodd ≤ 2 * #P2 := by
      apply mul2_2to1_244 hv hinj Lodd P2 ((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      intro p hp
      rcases Finset.mem_sdiff.1 hp with ⟨hpod, hnotU⟩
      have hpo := (Finset.mem_filter.1 hpod).1
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot; exact hnotU (Finset.mem_inter.2 ⟨hpod, Finset.mem_filter.2 ⟨hpo, hnot⟩⟩)
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      have hm2 : (u - v).val % 4 = 2 := by
        have hm := mul2_m4_244 (p.1 - p.2); rw [huv] at hm; have := (Finset.mem_filter.1 hpod).2; omega
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm2⟩, huv⟩
    have hs := Finset.card_sdiff_add_card_inter Podd Uodd
    have hi : Podd ∩ Uodd = Uodd := Finset.inter_eq_right.2 Finset.inter_subset_left
    rw [hi] at hs; change #Lodd + #Uodd = #Podd at hs; omega
  let S0 : Finset (ZMod 61) := P0.image fun p => (((p.1 - p.2).val / 4 : ℕ) : ZMod 61)
  have hS0_inj : Set.InjOn (fun p : ZMod 244 × ZMod 244 => (((p.1 - p.2).val / 4 : ℕ) : ZMod 61)) (P0 : Set _) := by
    intro p hp q hq heq
    have hp0 := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
    have hq0 := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    exact hinj_diff hp0.1 hq0.1 (div4_inj_244 _ _ (by rw [hp0.2, hq0.2]) heq)
  have hS0_card : #S0 = #P0 := Finset.card_image_of_injOn hS0_inj
  have hS0_nz : ∀ x ∈ S0, x ≠ 0 := by
    intro x hx hx0
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    have h1 := Finset.mem_filter.1 hp
    have hd0 : p.1 - p.2 = 0 := div4_inj_244 _ _ (by simp [h1.2]) (by simpa using hx0)
    exact (Finset.mem_offDiag.1 h1.1).2.2 (sub_eq_zero.1 hd0)
  have hS0_neg : ∀ x ∈ S0, -x ∈ S0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    have h1 := Finset.mem_filter.1 hp
    rcases Finset.mem_offDiag.1 h1.1 with ⟨p1, p2, hne⟩
    have hm' : (p.2 - p.1).val % 4 = 0 := by
      have hm := mod4_sub_244 p.2 p.1; have hm0 := mod4_sub_244 p.1 p.2; omega
    have hmem : (((p.2 - p.1).val / 4 : ℕ) : ZMod 61) ∈ S0 :=
      Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, hm'⟩, rfl⟩
    have hneg : p.2 - p.1 = -(p.1 - p.2) := by ring
    rw [hneg, div4_neg_244 _ h1.2] at hmem; exact hmem
  have hS0_exits_eq : #(S0.filter fun x => 2 * x ∉ S0) = #U0 := by
    have heq : (S0.filter fun x => 2 * x ∉ S0) = U0.image fun p => (((p.1 - p.2).val / 4 : ℕ) : ZMod 61) := by
      ext x
      simp only [S0, U0, U_ord, Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h2not⟩
        refine ⟨p, ⟨hp, (Finset.mem_filter.1 hp).1, ?_⟩, rfl⟩
        rintro ⟨u, hu, v, hv', huv⟩
        have huv_ne : u ≠ v := fun h => by
          subst h; rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1 with ⟨p1, p2, hne⟩
          exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
        have hm0 : (u - v).val % 4 = 0 := by
          have hm := mul2_m4_244 (p.1 - p.2); rw [huv] at hm; have := (Finset.mem_filter.1 hp).2; omega
        apply h2not
        rw [← div4_mul2_244 _ (Finset.mem_filter.1 hp).2, huv]
        exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, rfl⟩
      · rintro ⟨p, ⟨hp, _, hnotL⟩, rfl⟩
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        rintro ⟨q, hq, hqeq⟩
        rw [← div4_mul2_244 _ (Finset.mem_filter.1 hp).2] at hqeq
        have hm2 : (2 * (p.1 - p.2)).val % 4 = 0 := by rw [mul2_m4_244, (Finset.mem_filter.1 hp).2]
        have hd := div4_inj_244 _ _ (by rw [(Finset.mem_filter.1 hq).2, hm2]) hqeq
        rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1 with ⟨q1, q2, _⟩
        exact hnotL ⟨q.1, q1, q.2, q2, hd.symm⟩
    rw [heq, Finset.card_image_of_injOn (hS0_inj.mono Finset.inter_subset_left)]
  let c0 : ZMod 30 → Bool := fun i => decide ((2 : ZMod 61) ^ i.val ∈ S0)
  let T0 := Finset.univ.filter fun i : ZMod 30 => c0 i = true
  let Ex0 := Finset.univ.filter fun i : ZMod 30 => c0 i = true ∧ c0 (i + 1) = false
  let Dead0_c := Finset.univ.filter fun i : ZMod 30 => c0 i = true ∧ c0 (i + 1) = true ∧ c0 (i + 2) = false
  have hP0_2T0 : #P0 = 2 * #T0 := by
    let S1 := T0.image fun i => (2 : ZMod 61) ^ i.val
    let S2 := T0.image fun i => -((2 : ZMod 61) ^ i.val)
    have hcov : S0 = S1 ∪ S2 := by
      ext x; simp only [S1, S2, T0, c0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · intro hx; rcases zmod61_repr x (hS0_nz x hx) with ⟨i, rfl | rfl⟩
        · left; exact ⟨i, hx, rfl⟩
        · right; exact ⟨i, by simpa using hS0_neg _ hx, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact hi; exact hS0_neg _ hi
    have hd : Disjoint S1 S2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod61_inj i j).2 heq.symm
    rw [← hS0_card, hcov, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 (neg_injective h))]; ring
  have hU0_2Ex0 : #U0 = 2 * #Ex0 := by
    let E1 := Ex0.image fun i => (2 : ZMod 61) ^ i.val
    let E2 := Ex0.image fun i => -((2 : ZMod 61) ^ i.val)
    have hcov : (S0.filter fun x => 2 * x ∉ S0) = E1 ∪ E2 := by
      ext x; simp only [E1, E2, Ex0, c0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hx, h2not⟩
        rcases zmod61_repr x (hS0_nz x hx) with ⟨i, rfl | rfl⟩
        · left; refine ⟨i, ⟨hx, fun h1 => h2not ?_⟩, rfl⟩
          rcases zmod61_mul2_pow i with heq | heq <;> rw [heq]; exact h1; exact hS0_neg _ h1
        · right; refine ⟨i, ⟨by simpa using hS0_neg _ hx, fun h1 => h2not ?_⟩, rfl⟩
          rw [mul_neg]
          rcases zmod61_mul2_pow i with heq | heq <;> rw [heq]; exact hS0_neg _ h1; simpa using h1
      · rintro (⟨i, ⟨ht, hf⟩, rfl⟩ | ⟨i, ⟨ht, hf⟩, rfl⟩)
        · refine ⟨ht, fun h2 => ?_⟩
          rcases zmod61_mul2_pow i with heq | heq <;> rw [heq] at h2
          · exact hf h2
          · exact hf (by simpa using hS0_neg _ h2)
        · refine ⟨hS0_neg _ ht, fun h2 => ?_⟩
          have h2' : 2 * (2 : ZMod 61) ^ i.val ∈ S0 := by simpa [mul_neg] using hS0_neg _ h2
          rcases zmod61_mul2_pow i with heq | heq <;> rw [heq] at h2'
          · exact hf h2'
          · exact hf (by simpa using hS0_neg _ h2')
    have hd : Disjoint E1 E2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod61_inj i j).2 heq.symm
    rw [← hS0_exits_eq, hcov, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 (neg_injective h))]; ring
  have hDead0_le : 2 * #Dead0_c ≤ #(P0 ∩ Dead_ord) := by
    let D1 := Dead0_c.image fun i => (2 : ZMod 61) ^ i.val
    let D2 := Dead0_c.image fun i => -((2 : ZMod 61) ^ i.val)
    have hsub : D1 ∪ D2 ⊆ (P0 ∩ Dead_ord).image fun p => (((p.1 - p.2).val / 4 : ℕ) : ZMod 61) := by
      intro x hx
      have hgood : x ∈ S0 ∧ 2 * x ∈ S0 ∧ 2 * (2 * x) ∉ S0 := by
        rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_image.1 h with ⟨i, hi, rfl⟩
        · rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
          have h0' : (2 : ZMod 61) ^ i.val ∈ S0 := of_decide_eq_true h0
          have h1' : (2 : ZMod 61) ^ (i + 1).val ∈ S0 := of_decide_eq_true h1
          have h2' : (2 : ZMod 61) ^ (i + 2).val ∉ S0 := of_decide_eq_false h2
          refine ⟨h0', ?_, ?_⟩
          · rcases zmod61_mul2_pow i with heq | heq <;> rw [heq]; exact h1'; exact hS0_neg _ h1'
          · intro h4
            rcases zmod61_mul2_pow i with heq1 | heq1
            · rw [heq1] at h4
              rcases zmod61_mul2_pow (i + 1) with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4
              · exact h2' h4
              · exact h2' (by simpa using hS0_neg _ h4)
            · rw [heq1, mul_neg] at h4
              have h4' : 2 * (2 : ZMod 61) ^ (i + 1).val ∈ S0 := by simpa using hS0_neg _ h4
              rcases zmod61_mul2_pow (i + 1) with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4'
              · exact h2' h4'
              · exact h2' (by simpa using hS0_neg _ h4')
        · rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
          have h0' : (2 : ZMod 61) ^ i.val ∈ S0 := of_decide_eq_true h0
          have h1' : (2 : ZMod 61) ^ (i + 1).val ∈ S0 := of_decide_eq_true h1
          have h2' : (2 : ZMod 61) ^ (i + 2).val ∉ S0 := of_decide_eq_false h2
          refine ⟨hS0_neg _ h0', ?_, ?_⟩
          · rw [mul_neg]
            rcases zmod61_mul2_pow i with heq | heq <;> rw [heq]; exact hS0_neg _ h1'; simpa using h1'
          · intro h4
            have h4' : 2 * (2 * (2 : ZMod 61) ^ i.val) ∈ S0 := by
              have := hS0_neg _ h4; simpa [mul_neg] using this
            rcases zmod61_mul2_pow i with heq1 | heq1
            · rw [heq1] at h4'
              rcases zmod61_mul2_pow (i + 1) with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4'
              · exact h2' h4'
              · exact h2' (by simpa using hS0_neg _ h4')
            · rw [heq1, mul_neg] at h4'
              have h4'' : 2 * (2 : ZMod 61) ^ (i + 1).val ∈ S0 := by simpa using hS0_neg _ h4'
              rcases zmod61_mul2_pow (i + 1) with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4''
              · exact h2' h4''
              · exact h2' (by simpa using hS0_neg _ h4'')
      rcases Finset.mem_image.1 hgood.1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hgood.2.1 with ⟨q, hq, hqeq⟩
      have h2pq : 2 * (p.1 - p.2) = q.1 - q.2 := by
        rw [← div4_mul2_244 _ (Finset.mem_filter.1 hp).2] at hqeq
        have hm2 : (2 * (p.1 - p.2)).val % 4 = 0 := by rw [mul2_m4_244, (Finset.mem_filter.1 hp).2]
        exact div4_inj_244 _ _ (by rw [hm2, (Finset.mem_filter.1 hq).2]) hqeq.symm
      have hqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v := by
        rintro ⟨u, hu, v, hv', huv⟩
        have huv_ne : u ≠ v := fun h => by
          subst h; rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1 with ⟨q1, q2, hne⟩
          exact hne (mul_two_eq_of_inj hinj q1 q2 (by linear_combination huv))
        have hm0 : (u - v).val % 4 = 0 := by
          have hm := mul2_m4_244 (q.1 - q.2); rw [huv] at hm; have := (Finset.mem_filter.1 hq).2; omega
        apply hgood.2.2
        rw [← hqeq, ← div4_mul2_244 _ (Finset.mem_filter.1 hq).2, huv]
        exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, rfl⟩
      exact Finset.mem_image.2 ⟨p, Finset.mem_inter.2 ⟨hp, mem_dead_of_mul2_mem_U
        (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hqU h2pq⟩, rfl⟩
    have hd : Disjoint D1 D2 := Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨j, _, heq⟩
      exact (zmod61_inj i j).2 heq.symm
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod61_inj i j).1 (neg_injective h)),
      Finset.card_image_of_injOn (hS0_inj.mono Finset.inter_subset_left)] at hc
    omega
  have hP0_lt60 : #P0 < 60 := by
    have hc := Finset.card_le_card (Finset.filter_subset (fun p : ZMod 244 × ZMod 244 => (p.1 - p.2).val % 4 = 0) A.offDiag)
    change #P0 ≤ #A.offDiag at hc
    rw [Finset.offDiag_card, hA] at hc; omega
  have hU0_ge2 : 0 < #P0 → 2 ≤ #U0 := by
    intro hpos
    by_contra hlt
    have hEx0_0 : #Ex0 = 0 := by omega
    rcases card_of_zero_exits c0 hEx0_0 with h | h <;> (change #T0 = _ at h; omega)
  have hQ4_02 : #Q4 = 0 ∨ #Q4 = 2 := by
    rcases hQ4_ev with ⟨kq, hkq⟩; change #Q4 = kq + kq at hkq; change #Q4 ≤ 2 at hQ4_le; omega
  have hpart_cases := mod4_cases_244 hsumEO hE2 hEO hE_split hO_split hQ4_le hQ4_02
    (by omega : 4 * (#U0 + #U2 + #Uodd) ≤ 18 + 3 * #Q4)
    (fun h => hU0_ge2 (by omega))
    (by omega) hQ4_le_Uodd (by omega)
  rw [← hP0_card, ← hP2_card, ← hPodd_card] at hpart_cases
  have hDead0_le_Dead : #(P0 ∩ Dead_ord) ≤ #Dead_ord := Finset.card_le_card Finset.inter_subset_right
  rcases hpart_cases with ⟨hP0_22, hP2_10, hPodd_24⟩ | ⟨hP0_20, hP2_12, hPodd_24, hC5⟩ | ⟨hP0_16, hP2_16, hPodd_24, hC4⟩
  · have hU0_ge := hU0_ge2 (by omega)
    have hDead0_0 : #Dead0_c = 0 := by omega
    have hle := card_le_exits_of_no_dead c0 (by change #T0 < 30; omega) hDead0_0
    change #T0 ≤ #Ex0 at hle
    omega
  · have hU0_ge := hU0_ge2 (by omega)
    have hEx0_cases : #Ex0 = 1 ∨ (#Ex0 = 2 ∧ #Dead0_c ≤ 1) := by
      have h1 : #Ex0 ≤ 2 := by omega
      rcases (show #Ex0 = 1 ∨ #Ex0 = 2 by omega) with h1 | h2
      · exact Or.inl h1
      · right
        have hDead_le2 : #Dead_ord ≤ 2 := by
          rcases hQ4_02 with hq0 | hq2
          · omega
          · have hD0 : #Dead0_c = 0 := by omega
            have hle := card_le_exits_of_no_dead c0 (by change #T0 < 30; omega) hD0
            change #T0 ≤ #Ex0 at hle; omega
        exact ⟨h2, by omega⟩
    rcases hEx0_cases with hEx1 | ⟨hEx2, hDead1⟩
    · obtain ⟨r0, hr0⟩ := arc_of_period c0 (by change 0 < #T0; omega) (by change #T0 < 30; omega) (by change #Ex0 ≤ 1; omega)
      have hT10 : #T0 = 10 := by omega
      have hdiff_in : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x - y).val % 4 = 0 →
          ((2 : ZMod 61) ^ (60 - r0.val % 60) * (((x - y).val / 4 : ℕ) : ZMod 61)).val ∈ S244_arc10 := by
        intro x hx y hy hne hm0
        have hdS : (((x - y).val / 4 : ℕ) : ZMod 61) ∈ S0 :=
          Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, hm0⟩, rfl⟩
        rcases zmod61_repr _ (hS0_nz _ hdS) with ⟨i, hi | hi⟩
        · rw [hi]
          rcases (hr0 i).1 (decide_eq_true (hi ▸ hdS)) with ⟨m, hm, rfl⟩
          rw [hT10] at hm
          rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
          · exact (zmod61_arc10_mem m hm).1
          · exact (zmod61_arc10_mem m hm).2
        · rw [hi, mul_neg]
          rcases (hr0 i).1 (decide_eq_true (by simpa [hi] using hS0_neg _ hdS)) with ⟨m, hm, rfl⟩
          rw [hT10] at hm
          rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
          · exact (zmod61_arc10_mem m hm).2
          · rw [neg_neg]; exact (zmod61_arc10_mem m hm).1
      rcases hC5 with hC1_5 | hC3_5
      · exact no_sidon_mod4_244 hv hinj C1 (Finset.filter_subset _ _) 1 (fun x hx => (Finset.mem_filter.1 hx).2)
          5 (by omega) hC1_5 r0 S244_arc10 S244_arc10_sorted S244_arc10_noSidon5
          (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
            (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))
      · exact no_sidon_mod4_244 hv hinj C3 (Finset.filter_subset _ _) 3 (fun x hx => (Finset.mem_filter.1 hx).2)
          5 (by omega) hC3_5 r0 S244_arc10 S244_arc10_sorted S244_arc10_noSidon5
          (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
            (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))
    · obtain ⟨r0, k, hk30, hr0⟩ := arc9_plus_one_of_period30 c0 (by change #T0 = 10; omega) hEx2 hDead1
      have hdiff_in : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x - y).val % 4 = 0 →
          ((2 : ZMod 61) ^ (60 - r0.val % 60) * (((x - y).val / 4 : ℕ) : ZMod 61)).val ∈ S244_arc9_plus k := by
        intro x hx y hy hne hm0
        have hdS : (((x - y).val / 4 : ℕ) : ZMod 61) ∈ S0 :=
          Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, hm0⟩, rfl⟩
        rcases zmod61_repr _ (hS0_nz _ hdS) with ⟨i, hi | hi⟩
        · rw [hi]
          rcases hr0 i (decide_eq_true (hi ▸ hdS)) with ⟨m, hm, rfl⟩ | rfl
          · rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
            · exact ((zmod61_arc9_plus_mem k hk30).1 m hm).1
            · exact ((zmod61_arc9_plus_mem k hk30).1 m hm).2
          · rcases zmod61_unit_mul_pow_cancel r0 k with h | h <;> rw [h]
            · exact (zmod61_arc9_plus_mem k hk30).2.1
            · exact (zmod61_arc9_plus_mem k hk30).2.2
        · rw [hi, mul_neg]
          rcases hr0 i (decide_eq_true (by simpa [hi] using hS0_neg _ hdS)) with ⟨m, hm, rfl⟩ | rfl
          · rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
            · exact ((zmod61_arc9_plus_mem k hk30).1 m hm).2
            · rw [neg_neg]; exact ((zmod61_arc9_plus_mem k hk30).1 m hm).1
          · rcases zmod61_unit_mul_pow_cancel r0 k with h | h <;> rw [h]
            · exact (zmod61_arc9_plus_mem k hk30).2.2
            · rw [neg_neg]; exact (zmod61_arc9_plus_mem k hk30).2.1
      rcases hC5 with hC1_5 | hC3_5
      · exact no_sidon_mod4_244 hv hinj C1 (Finset.filter_subset _ _) 1 (fun x hx => (Finset.mem_filter.1 hx).2)
          5 (by omega) hC1_5 r0 (S244_arc9_plus k) (S244_arc9_plus_sorted k hk30) (S244_arc9_plus_noSidon5 k hk30)
          (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
            (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))
      · exact no_sidon_mod4_244 hv hinj C3 (Finset.filter_subset _ _) 3 (fun x hx => (Finset.mem_filter.1 hx).2)
          5 (by omega) hC3_5 r0 (S244_arc9_plus k) (S244_arc9_plus_sorted k hk30) (S244_arc9_plus_noSidon5 k hk30)
          (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
            (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))
  · let L2 := P2 \ U2
    have hDead2_lb : #U0 ≤ #U2 + #(P2 ∩ Dead_ord) := by
      let Im2 := L2.image fun p => 2 * (p.1 - p.2)
      let DU0 := U0.image fun p => p.1 - p.2
      let DP0 := P0.image fun p => p.1 - p.2
      have hIm2_sub : Im2 ⊆ DP0 := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_sdiff.1 hp with ⟨hp2, hnotU2⟩
        have hpo := (Finset.mem_filter.1 hp2).1
        have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
          by_contra hnot; exact hnotU2 (Finset.mem_inter.2 ⟨hp2, Finset.mem_filter.2 ⟨hpo, hnot⟩⟩)
        rcases hL with ⟨u, hu, v, hv', huv⟩
        have huv_ne : u ≠ v := fun h => by
          subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
          exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
        have hm0 : (u - v).val % 4 = 0 := by
          have hm := mul2_m4_244 (p.1 - p.2); rw [huv] at hm; have := (Finset.mem_filter.1 hp2).2; omega
        exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, hm0⟩, huv.symm⟩
      have hDU0_sub : DU0 ⊆ DP0 := Finset.image_subset_image Finset.inter_subset_left
      have hinjL2 : Set.InjOn (fun p : ZMod 244 × ZMod 244 => 2 * (p.1 - p.2)) (L2 : Set _) := by
        intro p hp q hq heq
        have hp2 := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
        have hq2 := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)).1
        exact hinj_diff (Finset.mem_filter.1 hp2).1 (Finset.mem_filter.1 hq2).1
          (mul2_inj_m4_244 _ _ (by rw [(Finset.mem_filter.1 hp2).2, (Finset.mem_filter.1 hq2).2]) heq)
      have hIm2_card : #Im2 = #P2 - #U2 := by
        rw [Finset.card_image_of_injOn hinjL2]
        have hs := Finset.card_sdiff_add_card_inter P2 U2
        rw [Finset.inter_eq_right.2 Finset.inter_subset_left] at hs
        change #L2 + #U2 = #P2 at hs; omega
      have hDU0_card : #DU0 = #U0 :=
        Finset.card_image_of_injOn (hinj_diff.mono ((Finset.inter_subset_left).trans (Finset.filter_subset _ _)))
      have hDP0_card : #DP0 = #P0 := Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _))
      have hinter_le : #(Im2 ∩ DU0) ≤ #(P2 ∩ Dead_ord) := by
        have hsub : Im2 ∩ DU0 ⊆ (P2 ∩ Dead_ord).image fun p => 2 * (p.1 - p.2) := by
          intro x hx
          rcases Finset.mem_inter.1 hx with ⟨hx1, hx2⟩
          rcases Finset.mem_image.1 hx1 with ⟨p, hpL2, rfl⟩
          rcases Finset.mem_image.1 hx2 with ⟨q, hqU0, hqeq⟩
          have hp2 := (Finset.mem_sdiff.1 hpL2).1
          have hqU := (Finset.mem_inter.1 hqU0).2
          exact Finset.mem_image.2 ⟨p, Finset.mem_inter.2 ⟨hp2, mem_dead_of_mul2_mem_U
            (Finset.mem_filter.1 hp2).1 (Finset.mem_filter.1 hqU).1 (Finset.mem_filter.1 hqU).2 hqeq.symm⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hun := Finset.card_union_add_card_inter Im2 DU0
      have hun_le : #(Im2 ∪ DU0) ≤ #DP0 := Finset.card_le_card (Finset.union_subset hIm2_sub hDU0_sub)
      omega
    have hDead_sum : #(P0 ∩ Dead_ord) + #(P2 ∩ Dead_ord) ≤ #Dead_ord := by
      have hd : Disjoint (P0 ∩ Dead_ord) (P2 ∩ Dead_ord) := Finset.disjoint_left.2 fun p h1 h2 => by
        have a := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2
        have b := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2; omega
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hU0_ge := hU0_ge2 (by omega)
    have hDead0_ge1 : 1 ≤ #Dead0_c := by
      by_contra h0
      have hle := card_le_exits_of_no_dead c0 (by change #T0 < 30; omega) (by change #Dead0_c = 0; omega)
      change #T0 ≤ #Ex0 at hle
      change #Q4 ≤ 2 at hQ4_le; omega
    have hEx0_eq1 : #Ex0 = 1 := by
      rcases hQ4_02 with hq0 | hq2 <;> omega
    obtain ⟨r0, hr0⟩ := arc_of_period c0 (by change 0 < #T0; omega) (by change #T0 < 30; omega) (by change #Ex0 ≤ 1; omega)
    have hT8 : #T0 = 8 := by omega
    have hdiff_in : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x - y).val % 4 = 0 →
        ((2 : ZMod 61) ^ (60 - r0.val % 60) * (((x - y).val / 4 : ℕ) : ZMod 61)).val ∈ S244_arc8 := by
      intro x hx y hy hne hm0
      have hdS : (((x - y).val / 4 : ℕ) : ZMod 61) ∈ S0 :=
        Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, hm0⟩, rfl⟩
      rcases zmod61_repr _ (hS0_nz _ hdS) with ⟨i, hi | hi⟩
      · rw [hi]
        rcases (hr0 i).1 (decide_eq_true (hi ▸ hdS)) with ⟨m, hm, rfl⟩
        rw [hT8] at hm
        rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
        · exact (zmod61_arc8_mem m hm).1
        · exact (zmod61_arc8_mem m hm).2
      · rw [hi, mul_neg]
        rcases (hr0 i).1 (decide_eq_true (by simpa [hi] using hS0_neg _ hdS)) with ⟨m, hm, rfl⟩
        rw [hT8] at hm
        rcases zmod61_unit_mul_pow_cancel r0 m with h | h <;> rw [h]
        · exact (zmod61_arc8_mem m hm).2
        · rw [neg_neg]; exact (zmod61_arc8_mem m hm).1
    rcases hC4 with hC1_4 | hC3_4
    · exact no_sidon_mod4_244 hv hinj C1 (Finset.filter_subset _ _) 1 (fun x hx => (Finset.mem_filter.1 hx).2)
        4 (by omega) hC1_4 r0 S244_arc8 S244_arc8_sorted S244_arc8_noSidon4
        (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
          (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))
    · exact no_sidon_mod4_244 hv hinj C3 (Finset.filter_subset _ _) 3 (fun x hx => (Finset.mem_filter.1 hx).2)
        4 (by omega) hC3_4 r0 S244_arc8 S244_arc8_sorted S244_arc8_noSidon4
        (fun x hx y hy hne => hdiff_in x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
          (by have := mod4_sub_244 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega))

end Endgame244


section Endgame246

private def S246_A  : List Nat := [3, 6, 9, 12, 18, 21, 24, 27, 33, 36, 39, 41, 42, 45, 48, 51, 57, 66, 72, 75, 78, 81, 82, 84, 87, 90, 96, 99, 102, 105, 111, 114, 117, 120]
private def S246_P1 : List Nat := [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 27, 30, 32, 40, 41, 43, 48, 54, 59, 60, 63, 64, 69, 75, 80, 82, 83, 91, 93, 96, 99, 103, 107, 108, 111, 113, 115, 117, 118, 119, 120, 121, 122]
private def S246_P7 : List Nat := [3, 6, 7, 11, 12, 14, 15, 17, 22, 24, 27, 28, 30, 34, 35, 41, 44, 48, 53, 54, 55, 56, 60, 63, 67, 68, 69, 70, 75, 79, 82, 88, 89, 93, 95, 96, 99, 101, 106, 108, 109, 111, 112, 116, 117, 120]
private def S246_5  : List Nat := [3, 9, 18, 21, 33, 36, 39, 42, 45, 51, 57, 66, 72, 78, 81, 84, 87, 90, 102, 105, 114, 120]

private lemma S246_A_sorted  : S246_A.Pairwise (· < ·)  := by decide +kernel
private lemma S246_P1_sorted : S246_P1.Pairwise (· < ·) := by decide +kernel
private lemma S246_P7_sorted : S246_P7.Pairwise (· < ·) := by decide +kernel
private lemma S246_5_sorted  : S246_5.Pairwise (· < ·)  := by decide +kernel

private lemma S246_A_noSidon6  : checkNoSidon 123 S246_A 6 = true  := by decide +kernel
private lemma S246_P1_noSidon6 : checkNoSidon 123 S246_P1 6 = true := by decide +kernel
private lemma S246_P7_noSidon6 : checkNoSidon 123 S246_P7 6 = true := by decide +kernel
private lemma S246_5_noSidon5  : checkNoSidon 123 S246_5 5 = true  := by decide +kernel

private lemma zmod123_pow2_20 : (2 : ZMod 123) ^ 20 = 1 := by decide +kernel
private lemma zmod123_44_inv : (44 : ZMod 123) * 14 = 1 := by decide +kernel

private def orbTag123 (x : ZMod 123) : Nat :=
  if x = 0 then 0
  else if x = 41 ∨ x = 82 then 1
  else if ∃ i : ZMod 10, x = 3 * (2 : ZMod 123) ^ i.val ∨ x = -(3 * (2 : ZMod 123) ^ i.val) then 2
  else if ∃ i : ZMod 10, x = 9 * (2 : ZMod 123) ^ i.val ∨ x = -(9 * (2 : ZMod 123) ^ i.val) then 3
  else if ∃ i : ZMod 20, x = (2 : ZMod 123) ^ i.val ∨ x = -((2 : ZMod 123) ^ i.val) then 4
  else 5

private lemma zmod123_orb_cover :
    ∀ x : ZMod 123, x ≠ 0 →
      (x = 41 ∨ x = 82) ∨
      (∃ i : ZMod 10, x = 3 * (2 : ZMod 123) ^ i.val ∨ x = -(3 * (2 : ZMod 123) ^ i.val)) ∨
      (∃ i : ZMod 10, x = 9 * (2 : ZMod 123) ^ i.val ∨ x = -(9 * (2 : ZMod 123) ^ i.val)) ∨
      (∃ i : ZMod 20, x = (2 : ZMod 123) ^ i.val ∨ x = -((2 : ZMod 123) ^ i.val)) ∨
      (∃ i : ZMod 20, x = 7 * (2 : ZMod 123) ^ i.val ∨ x = -(7 * (2 : ZMod 123) ^ i.val)) := by
  decide +kernel

private lemma zmod123_orb_tags :
    (orbTag123 41 = 1 ∧ orbTag123 82 = 1) ∧
    (∀ i : ZMod 10, orbTag123 (3 * (2 : ZMod 123) ^ i.val) = 2 ∧ orbTag123 (-(3 * (2 : ZMod 123) ^ i.val)) = 2) ∧
    (∀ i : ZMod 10, orbTag123 (9 * (2 : ZMod 123) ^ i.val) = 3 ∧ orbTag123 (-(9 * (2 : ZMod 123) ^ i.val)) = 3) ∧
    (∀ i : ZMod 20, orbTag123 ((2 : ZMod 123) ^ i.val) = 4 ∧ orbTag123 (-((2 : ZMod 123) ^ i.val)) = 4) ∧
    (∀ i : ZMod 20, orbTag123 (7 * (2 : ZMod 123) ^ i.val) = 5 ∧ orbTag123 (-(7 * (2 : ZMod 123) ^ i.val)) = 5) := by
  decide +kernel

private lemma zmod123_tag1_iff : ∀ y : ZMod 123, orbTag123 y = 1 → y = 41 ∨ y = 82 := by decide +kernel
private lemma zmod123_tag2_iff :
    ∀ y : ZMod 123, orbTag123 y = 2 → ∃ i : ZMod 10, y = 3 * (2 : ZMod 123) ^ i.val ∨ y = -(3 * (2 : ZMod 123) ^ i.val) := by
  decide +kernel
private lemma zmod123_tag3_iff :
    ∀ y : ZMod 123, orbTag123 y = 3 → ∃ i : ZMod 10, y = 9 * (2 : ZMod 123) ^ i.val ∨ y = -(9 * (2 : ZMod 123) ^ i.val) := by
  decide +kernel
private lemma zmod123_tag4_iff :
    ∀ y : ZMod 123, orbTag123 y = 4 → ∃ i : ZMod 20, y = (2 : ZMod 123) ^ i.val ∨ y = -((2 : ZMod 123) ^ i.val) := by
  decide +kernel
private lemma zmod123_tag5_iff :
    ∀ y : ZMod 123, orbTag123 y = 5 → ∃ i : ZMod 20, y = 7 * (2 : ZMod 123) ^ i.val ∨ y = -(7 * (2 : ZMod 123) ^ i.val) := by
  decide +kernel

private lemma zmod123_tag_range :
    ∀ y : ZMod 123, y ≠ 0 →
      orbTag123 y = 1 ∨ orbTag123 y = 2 ∨ orbTag123 y = 3 ∨ orbTag123 y = 4 ∨ orbTag123 y = 5 := by
  decide +kernel

private lemma zmod123_mod3_tag :
    ∀ x : ZMod 123, x ≠ 0 → (x.val % 3 = 0 ↔ orbTag123 x = 2 ∨ orbTag123 x = 3) := by
  decide +kernel

private lemma zmod123_orb_sz :
    ∀ x : ZMod 123, x ≠ 0 →
      #((Finset.range 20).image (fun k => (2 : ZMod 123) ^ k * x) ∪
        (Finset.range 20).image (fun k => -((2 : ZMod 123) ^ k * x))) =
      if orbTag123 x = 1 then 2 else if orbTag123 x = 2 ∨ orbTag123 x = 3 then 20 else 40 := by
  decide +kernel

private lemma zmod123_orb_eq_tag :
    ∀ x : ZMod 123, x ≠ 0 →
      ((Finset.range 20).image (fun k => (2 : ZMod 123) ^ k * x) ∪
       (Finset.range 20).image (fun k => -((2 : ZMod 123) ^ k * x))) =
      Finset.univ.filter fun y : ZMod 123 => orbTag123 y = orbTag123 x := by
  decide +kernel

private lemma zmod123_O3_inj :
    ∀ i j : ZMod 10,
      (3 * (2 : ZMod 123) ^ i.val = 3 * (2 : ZMod 123) ^ j.val → i = j) ∧
      (3 * (2 : ZMod 123) ^ i.val ≠ -(3 * (2 : ZMod 123) ^ j.val)) := by
  decide +kernel

private lemma zmod123_O9_inj :
    ∀ i j : ZMod 10,
      (9 * (2 : ZMod 123) ^ i.val = 9 * (2 : ZMod 123) ^ j.val → i = j) ∧
      (9 * (2 : ZMod 123) ^ i.val ≠ -(9 * (2 : ZMod 123) ^ j.val)) := by
  decide +kernel

private lemma zmod123_P1_inj :
    ∀ i j : ZMod 20,
      ((2 : ZMod 123) ^ i.val = (2 : ZMod 123) ^ j.val → i = j) ∧
      ((2 : ZMod 123) ^ i.val ≠ -((2 : ZMod 123) ^ j.val)) := by
  decide +kernel

private lemma zmod123_P7_inj :
    ∀ i j : ZMod 20,
      (7 * (2 : ZMod 123) ^ i.val = 7 * (2 : ZMod 123) ^ j.val → i = j) ∧
      (7 * (2 : ZMod 123) ^ i.val ≠ -(7 * (2 : ZMod 123) ^ j.val)) := by
  decide +kernel

private lemma zmod123_mul2_steps :
    (∀ i : ZMod 10,
      (2 * (3 * (2 : ZMod 123) ^ i.val) = 3 * (2 : ZMod 123) ^ (i + 1).val ∨
       2 * (3 * (2 : ZMod 123) ^ i.val) = -(3 * (2 : ZMod 123) ^ (i + 1).val)) ∧
      (2 * (9 * (2 : ZMod 123) ^ i.val) = 9 * (2 : ZMod 123) ^ (i + 1).val ∨
       2 * (9 * (2 : ZMod 123) ^ i.val) = -(9 * (2 : ZMod 123) ^ (i + 1).val))) ∧
    (∀ i : ZMod 20,
      2 * ((2 : ZMod 123) ^ i.val) = (2 : ZMod 123) ^ (i + 1).val ∧
      2 * (7 * (2 : ZMod 123) ^ i.val) = 7 * (2 : ZMod 123) ^ (i + 1).val) := by
  decide +kernel

private lemma zmod123_in_S_A_from_O3 :
    ∀ (r0 : ZMod 10),
      let u := (2 : ZMod 123) ^ (20 - r0.val)
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 3) → (u * x).val ∈ S246_A) ∧
      (∀ m : ℕ, m < 6 → (u * (3 * (2 : ZMod 123) ^ (r0 + (m : ZMod 10)).val)).val ∈ S246_A ∧
                        (u * (-(3 * (2 : ZMod 123) ^ (r0 + (m : ZMod 10)).val))).val ∈ S246_A) := by
  decide +kernel

private lemma zmod123_in_S_A_from_O9 :
    ∀ (r0 : ZMod 10), ∃ s : ZMod 10,
      let u := (2 : ZMod 123) ^ (20 - s.val) * 44
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 2) → (u * x).val ∈ S246_A) ∧
      (∀ m : ℕ, m < 6 → (u * (9 * (2 : ZMod 123) ^ (r0 + (m : ZMod 10)).val)).val ∈ S246_A ∧
                        (u * (-(9 * (2 : ZMod 123) ^ (r0 + (m : ZMod 10)).val))).val ∈ S246_A) := by
  decide +kernel

private lemma zmod123_in_S_P1_O3 :
    ∀ (r0 : ZMod 20),
      let u := (2 : ZMod 123) ^ (20 - r0.val)
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 2) → (u * x).val ∈ S246_P1) ∧
      (∀ m : ℕ, m < 12 → (u * ((2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val)).val ∈ S246_P1 ∧
                         (u * (-((2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val))).val ∈ S246_P1) := by
  decide +kernel

private lemma zmod123_in_S_P7_O3 :
    ∀ (r0 : ZMod 20),
      let u := (2 : ZMod 123) ^ (20 - r0.val)
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 2) → (u * x).val ∈ S246_P7) ∧
      (∀ m : ℕ, m < 12 → (u * (7 * (2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val)).val ∈ S246_P7 ∧
                         (u * (-(7 * (2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val))).val ∈ S246_P7) := by
  decide +kernel

private lemma zmod123_in_S_P7_O9 :
    ∀ (r0 : ZMod 20), ∃ s : ZMod 20,
      let u := (2 : ZMod 123) ^ (20 - s.val) * 44
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 3) → (u * x).val ∈ S246_P7) ∧
      (∀ m : ℕ, m < 12 → (u * ((2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val)).val ∈ S246_P7 ∧
                         (u * (-((2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val))).val ∈ S246_P7) := by
  decide +kernel

private lemma zmod123_in_S_P1_O9 :
    ∀ (r0 : ZMod 20), ∃ s : ZMod 20,
      let u := (2 : ZMod 123) ^ (20 - s.val) * 44
      (∀ x : ZMod 123, (orbTag123 x = 1 ∨ orbTag123 x = 3) → (u * x).val ∈ S246_P1) ∧
      (∀ m : ℕ, m < 12 → (u * (7 * (2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val)).val ∈ S246_P1 ∧
                         (u * (-(7 * (2 : ZMod 123) ^ (r0 + (m : ZMod 20)).val))).val ∈ S246_P1) := by
  decide +kernel

private lemma zmod123_in_S5_O9_plus_O3 :
    ∀ (r0 : ZMod 10),
      let u := (2 : ZMod 123) ^ (20 - r0.val)
      (∀ x : ZMod 123, orbTag123 x = 3 → (u * x).val ∈ S246_5) ∧
      (u * (3 * (2 : ZMod 123) ^ r0.val)).val ∈ S246_5 ∧
      (u * (-(3 * (2 : ZMod 123) ^ r0.val))).val ∈ S246_5 := by
  decide +kernel

private lemma zmod123_in_S5_O3_plus_O9 :
    ∀ (r0 : ZMod 10), ∃ s : ZMod 10,
      let u := (2 : ZMod 123) ^ (20 - s.val) * 44
      (∀ x : ZMod 123, orbTag123 x = 2 → (u * x).val ∈ S246_5) ∧
      (u * (9 * (2 : ZMod 123) ^ r0.val)).val ∈ S246_5 ∧
      (u * (-(9 * (2 : ZMod 123) ^ r0.val))).val ∈ S246_5 := by
  decide +kernel

private lemma zmod123_unit_inj_2pow (k : ℕ) :
    Function.Injective (fun x : ZMod 123 => (2 : ZMod 123) ^ k * x) := by
  have hk : k % 20 < 20 := Nat.mod_lt k (by omega)
  have hinv : (2 : ZMod 123) ^ (20 - k % 20) * (2 : ZMod 123) ^ k = 1 := by
    have h1 : (2 : ZMod 123) ^ k = (2 : ZMod 123) ^ (k % 20) := by
      conv_lhs => rw [← Nat.div_add_mod k 20, pow_add, pow_mul, zmod123_pow2_20, one_pow, one_mul]
    rw [h1, ← pow_add, Nat.sub_add_cancel (le_of_lt hk), zmod123_pow2_20]
  intro x y h
  have h1 := congrArg ((2 : ZMod 123) ^ (20 - k % 20) * ·) h
  simpa only [← mul_assoc, hinv, one_mul] using h1

private lemma zmod123_unit_inj_44 : Function.Injective (fun x : ZMod 123 => (44 : ZMod 123) * x) := by
  intro x y h
  have h1 := congrArg ((14 : ZMod 123) * ·) h
  have hinv : (14 : ZMod 123) * 44 = 1 := by rw [mul_comm]; exact zmod123_44_inv
  simpa only [← mul_assoc, hinv, one_mul] using h1

private lemma no_sidon_zmod123 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 246)))
    (C : Finset (ZMod 246)) (hCA : C ⊆ A) (hCodd : ∀ x ∈ C, x.val % 2 = 1)
    (k : ℕ) (hk : 1 ≤ k) (hCk : #C = k)
    (u : ZMod 123) (hu_inj : Function.Injective (fun x : ZMod 123 => u * x))
    (L : List Nat) (hL_sorted : L.Pairwise (· < ·)) (hchk : checkNoSidon 123 L k = true)
    (hdiff_in : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (u * (((x - y).val / 2 : ℕ) : ZMod 123)).val ∈ L) : False := by
  classical
  let B : Finset (ZMod 123) := C.image fun a => u * ((a.val / 2 : ℕ) : ZMod 123)
  have hB_card : #B = k := by
    rw [Finset.card_image_of_injOn, hCk]
    intro x hx y hy heq
    exact odd_parity_proj_inj (M := 123) (by omega)
      (by rw [hCodd x (Finset.mem_coe.1 hx), hCodd y (Finset.mem_coe.1 hy)]) (hu_inj heq)
  apply no_sidon_of_check (M := 123) (by omega) L hL_sorted k hk hchk B hB_card
  · intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    have heq : u * ((a.val / 2 : ℕ) : ZMod 123) - u * ((b.val / 2 : ℕ) : ZMod 123) =
        u * (((a - b).val / 2 : ℕ) : ZMod 123) := by
      rw [odd_parity_proj_diff (M := 123) (by omega) (by rw [hCodd a ha, hCodd b hb])]; ring
    rw [heq]; exact hdiff_in a ha b hb hab
  · intro x1 hx1 y1 hy1 hne1 x2 hx2 y2 hy2 hne2 heq
    rcases Finset.mem_image.1 hx1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.1 hy1 with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨b2, hb2, rfl⟩
    have h1 : ((a1.val / 2 : ℕ) : ZMod 123) - ((b1.val / 2 : ℕ) : ZMod 123) =
              ((a2.val / 2 : ℕ) : ZMod 123) - ((b2.val / 2 : ℕ) : ZMod 123) :=
      hu_inj (by linear_combination heq)
    rw [← odd_parity_proj_diff (M := 123) (by omega) (by rw [hCodd a1 ha1, hCodd b1 hb1]),
        ← odd_parity_proj_diff (M := 123) (by omega) (by rw [hCodd a2 ha2, hCodd b2 hb2])] at h1
    have hdiff_eq : a1 - b1 = a2 - b2 := halve_even_inj (M := 123) (by omega)
      (by rw [val_sub_mod_two (by omega) (by omega)]; have := hCodd a1 ha1; have := hCodd b1 hb1; omega)
      (by rw [val_sub_mod_two (by omega) (by omega)]; have := hCodd a2 ha2; have := hCodd b2 hb2; omega) h1
    have hu := uniq_diff_of_inj hv hinj (hCA ha1) (hCA hb1) (hCA ha2) (hCA hb2) (fun h => hne1 (by rw [h])) hdiff_eq
    exact ⟨by rw [hu.1], by rw [hu.2]⟩

private lemma mod3_sub_246 (x y : ZMod 246) : (x - y).val % 3 = (x.val + 3 - y.val % 3) % 3 := by
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hy0]
    have h1 : (x.val + (246 - y.val)) % 246 % 3 = (x.val + (246 - y.val)) % 3 := by omega
    rw [h1]; omega

private lemma mul2_m3_246 (x : ZMod 246) : (2 * x).val % 3 = 0 ↔ x.val % 3 = 0 := by
  revert x; decide +kernel

private lemma halve_m3_246 (x : ZMod 246) (hx : x.val % 2 = 0) :
    (((x.val / 2 : ℕ) : ZMod 123)).val % 3 = 0 ↔ x.val % 3 = 0 := by
  revert x; decide +kernel

private lemma card_mod3_zero_246 :
    #(Finset.univ.filter fun x : ZMod 246 => x.val % 3 = 0) = 82 := by decide +kernel

private lemma no_all_same_mod3_246 {A : Finset (ZMod 246)} (hv : IsValidMod A) (hA : #A = 8)
    (r : ℕ) (hall : ∀ a ∈ A, a.val % 3 = r) : False := by
  classical
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 (by omega : 0 < #A)
  let A' : Finset (ZMod 246) := A.image (· + (-a0))
  have hv' : IsValidMod A' := valid_translate hv (-a0)
  have hA' : #A' = 8 := by rw [Finset.card_image_of_injective _ (add_left_injective (-a0)), hA]
  have hA'3 : ∀ x ∈ A', x.val % 3 = 0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    have hsub : a + (-a0) = a - a0 := (sub_eq_add_neg a a0).symm
    rw [hsub]
    have hm := mod3_sub_246 a a0; have h1 := hall a ha; have h2 := hall a0 ha0; omega
  have h0A' : (0 : ZMod 246) ∈ A' := Finset.mem_image.2 ⟨a0, ha0, add_neg_cancel a0⟩
  let S4 := (A'.powersetCard 4).image fun P => ∑ x ∈ P, x
  let S0 := (A'.powersetCard 2).image fun P => 2 * (0 : ZMod 246) + ∑ x ∈ P, x
  have hS4_card : #S4 = 70 := by rw [card_powersetCard_sum hv' 4, hA']; decide
  have hS0_card : #S0 = 28 := by
    rw [Finset.card_image_of_injOn (fun P hP Q hQ heq => subset_sum_inj hv' 2 hP hQ (by linear_combination heq)),
      Finset.card_powersetCard, hA']; decide
  have hdj : Disjoint S0 S4 := by
    rw [Finset.disjoint_left]
    intro g hg0 hg4
    rcases Finset.mem_image.1 hg0 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg4 with ⟨Q, hQ, hQsum⟩
    rw [Finset.mem_powersetCard] at hP hQ
    let M : Multiset (ZMod 246) := 0 ::ₘ 0 ::ₘ P.val
    have hmeq := multiset_eq_of_valid hv' M
      (fun x hx => by simp [M] at hx; rcases hx with rfl | hx; exact h0A'; exact hP.1 hx)
      Q hQ.1 (by simp [M, hP.2, hQ.2]) (by simp [M]; linear_combination -hQsum)
    have h1 : 2 ≤ M.count 0 := by simp [M]
    have h2 : Q.val.count 0 ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup 0
    rw [hmeq] at h1; omega
  have hsum_m3 : ∀ T : Finset (ZMod 246), T ⊆ A' → (∑ x ∈ T, x).val % 3 = 0 := by
    intro T hTA
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : a.val % 3 = 0 := hA'3 a (hTA (Finset.mem_insert_self a s))
      have h2 : (∑ x ∈ s, x).val % 3 = 0 := ih (Finset.Subset.trans (Finset.subset_insert a s) hTA)
      rw [ZMod.val_add]; omega
  have hsub : S0 ∪ S4 ⊆ Finset.univ.filter fun x : ZMod 246 => x.val % 3 = 0 := by
    intro g hg
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hg with h | h <;> rcases Finset.mem_image.1 h with ⟨P, hP, rfl⟩
    · simp only [mul_zero, zero_add]; exact hsum_m3 P (Finset.mem_powersetCard.1 hP).1
    · exact hsum_m3 P (Finset.mem_powersetCard.1 hP).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdj, hS0_card, hS4_card, card_mod3_zero_246] at hc
  omega

private lemma mod3_ge6_of_sum6 {o0 o1 o2 : ℕ} (ho : o0 + o1 + o2 = 6) :
    6 ≤ o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) := by
  have ho0 : o0 = 0 ∨ o0 = 1 ∨ o0 = 2 ∨ o0 = 3 ∨ o0 = 4 ∨ o0 = 5 ∨ o0 = 6 := by omega
  have ho1 : o1 = 0 ∨ o1 = 1 ∨ o1 = 2 ∨ o1 = 3 ∨ o1 = 4 ∨ o1 = 5 ∨ o1 = 6 := by omega
  have ho2 : o2 = 6 - o0 - o1 := by omega
  subst ho2
  rcases ho0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ho1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mod3_counts_246 {o0 o1 o2 e0 e1 e2 : ℕ}
    (ho : o0 + o1 + o2 = 6) (he : e0 + e1 + e2 = 2)
    (hnot_all : ¬ (o0 + e0 = 8 ∨ o1 + e1 = 8 ∨ o2 + e2 = 8))
    (h0_le : 2 * (o0 * e0 + o1 * e1 + o2 * e2) ≤
      o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1))
    (hnz_le : 24 - 2 * (o0 * e0 + o1 * e1 + o2 * e2) ≤
      32 - (o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1))) :
    8 ≤ o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1) ∧
    o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1) ≤ 22 ∧
    ((o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1) = 20 ∨
      o0 * (o0 - 1) + o1 * (o1 - 1) + o2 * (o2 - 1) + e0 * (e0 - 1) + e1 * (e1 - 1) + e2 * (e2 - 1) = 22) →
      o0 = 5 ∨ o1 = 5 ∨ o2 = 5) := by
  have ho0 : o0 = 0 ∨ o0 = 1 ∨ o0 = 2 ∨ o0 = 3 ∨ o0 = 4 ∨ o0 = 5 ∨ o0 = 6 := by omega
  have ho1 : o1 = 0 ∨ o1 = 1 ∨ o1 = 2 ∨ o1 = 3 ∨ o1 = 4 ∨ o1 = 5 ∨ o1 = 6 := by omega
  have he0 : e0 = 0 ∨ e0 = 1 ∨ e0 = 2 := by omega
  have he1 : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by omega
  have ho2 : o2 = 6 - o0 - o1 := by omega
  have he2 : e2 = 2 - e0 - e1 := by omega
  subst ho2; subst he2
  rcases ho0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ho1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals (rcases he0 with rfl | rfl | rfl <;> rcases he1 with rfl | rfl | rfl <;> omega)

private lemma kill_P1P7_arc_246 {S : Finset (ZMod 123)}
    (hS_nz : ∀ x ∈ S, x ≠ 0) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hkill_O6 : ∀ (u : ZMod 123), Function.Injective (fun x : ZMod 123 => u * x) →
      ∀ (L : List Nat), L.Pairwise (· < ·) → checkNoSidon 123 L 6 = true →
      (∀ d ∈ S, (u * d).val ∈ L) → False)
    (h39_one : (∀ i : ZMod 10, 9 * (2 : ZMod 123) ^ i.val ∉ S) ∨
               (∀ i : ZMod 10, 3 * (2 : ZMod 123) ^ i.val ∉ S))
    (h17_arc : (∃ r0 : ZMod 20, (∀ i : ZMod 20, (2 : ZMod 123) ^ i.val ∈ S → ∃ m : ℕ, m < 12 ∧ i = r0 + (m : ZMod 20)) ∧
                                (∀ i : ZMod 20, 7 * (2 : ZMod 123) ^ i.val ∉ S)) ∨
               (∃ r0 : ZMod 20, (∀ i : ZMod 20, 7 * (2 : ZMod 123) ^ i.val ∈ S → ∃ m : ℕ, m < 12 ∧ i = r0 + (m : ZMod 20)) ∧
                                (∀ i : ZMod 20, (2 : ZMod 123) ^ i.val ∉ S))) : False := by
  rcases h17_arc with ⟨r0, h1_arc, h7_empty⟩ | ⟨r0, h7_arc, h1_empty⟩
  · rcases h39_one with h9_empty | h3_empty
    · refine hkill_O6 ((2 : ZMod 123) ^ (20 - r0.val)) (zmod123_unit_inj_2pow _) S246_P1 S246_P1_sorted S246_P1_noSidon6 fun d hd => ?_
      rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
      · exact (zmod123_in_S_P1_O3 r0).1 41 (Or.inl zmod123_orb_tags.1.1)
      · exact (zmod123_in_S_P1_O3 r0).1 82 (Or.inl zmod123_orb_tags.1.2)
      · exact (zmod123_in_S_P1_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.1 i).1)
      · exact (zmod123_in_S_P1_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.1 i).2)
      · exact absurd hd (h9_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h9_empty i)
      · rcases h1_arc i hd with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_P1_O3 r0).2 m hm).1
      · rcases h1_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_P1_O3 r0).2 m hm).2
      · exact absurd hd (h7_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h7_empty i)
    · obtain ⟨s, hs⟩ := zmod123_in_S_P7_O9 r0
      refine hkill_O6 ((2 : ZMod 123) ^ (20 - s.val) * 44)
        (fun x y h => zmod123_unit_inj_44 (zmod123_unit_inj_2pow _ (by linear_combination h)))
        S246_P7 S246_P7_sorted S246_P7_noSidon6 fun d hd => ?_
      rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
      · exact hs.1 41 (Or.inl zmod123_orb_tags.1.1)
      · exact hs.1 82 (Or.inl zmod123_orb_tags.1.2)
      · exact absurd hd (h3_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h3_empty i)
      · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).1)
      · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).2)
      · rcases h1_arc i hd with ⟨m, hm, rfl⟩; exact (hs.2 m hm).1
      · rcases h1_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact (hs.2 m hm).2
      · exact absurd hd (h7_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h7_empty i)
  · rcases h39_one with h9_empty | h3_empty
    · refine hkill_O6 ((2 : ZMod 123) ^ (20 - r0.val)) (zmod123_unit_inj_2pow _) S246_P7 S246_P7_sorted S246_P7_noSidon6 fun d hd => ?_
      rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
      · exact (zmod123_in_S_P7_O3 r0).1 41 (Or.inl zmod123_orb_tags.1.1)
      · exact (zmod123_in_S_P7_O3 r0).1 82 (Or.inl zmod123_orb_tags.1.2)
      · exact (zmod123_in_S_P7_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.1 i).1)
      · exact (zmod123_in_S_P7_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.1 i).2)
      · exact absurd hd (h9_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h9_empty i)
      · exact absurd hd (h1_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h1_empty i)
      · rcases h7_arc i hd with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_P7_O3 r0).2 m hm).1
      · rcases h7_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_P7_O3 r0).2 m hm).2
    · obtain ⟨s, hs⟩ := zmod123_in_S_P1_O9 r0
      refine hkill_O6 ((2 : ZMod 123) ^ (20 - s.val) * 44)
        (fun x y h => zmod123_unit_inj_44 (zmod123_unit_inj_2pow _ (by linear_combination h)))
        S246_P1 S246_P1_sorted S246_P1_noSidon6 fun d hd => ?_
      rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
      · exact hs.1 41 (Or.inl zmod123_orb_tags.1.1)
      · exact hs.1 82 (Or.inl zmod123_orb_tags.1.2)
      · exact absurd hd (h3_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h3_empty i)
      · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).1)
      · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).2)
      · exact absurd hd (h1_empty i)
      · exact absurd (by simpa using hS_neg _ hd) (h1_empty i)
      · rcases h7_arc i hd with ⟨m, hm, rfl⟩; exact (hs.2 m hm).1
      · rcases h7_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact (hs.2 m hm).2

private lemma kill_O3O9_arc_246 {S : Finset (ZMod 123)}
    (hS_nz : ∀ x ∈ S, x ≠ 0) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hkill_O6 : ∀ (u : ZMod 123), Function.Injective (fun x : ZMod 123 => u * x) →
      ∀ (L : List Nat), L.Pairwise (· < ·) → checkNoSidon 123 L 6 = true →
      (∀ d ∈ S, (u * d).val ∈ L) → False)
    (h1_empty : ∀ i : ZMod 20, (2 : ZMod 123) ^ i.val ∉ S)
    (h7_empty : ∀ i : ZMod 20, 7 * (2 : ZMod 123) ^ i.val ∉ S)
    (h39_arc : (∃ r0 : ZMod 10, ∀ i : ZMod 10, 3 * (2 : ZMod 123) ^ i.val ∈ S → ∃ m : ℕ, m < 6 ∧ i = r0 + (m : ZMod 10)) ∨
               (∃ r0 : ZMod 10, ∀ i : ZMod 10, 9 * (2 : ZMod 123) ^ i.val ∈ S → ∃ m : ℕ, m < 6 ∧ i = r0 + (m : ZMod 10))) : False := by
  rcases h39_arc with ⟨r0, h3_arc⟩ | ⟨r0, h9_arc⟩
  · refine hkill_O6 ((2 : ZMod 123) ^ (20 - r0.val)) (zmod123_unit_inj_2pow _) S246_A S246_A_sorted S246_A_noSidon6 fun d hd => ?_
    rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
    · exact (zmod123_in_S_A_from_O3 r0).1 41 (Or.inl zmod123_orb_tags.1.1)
    · exact (zmod123_in_S_A_from_O3 r0).1 82 (Or.inl zmod123_orb_tags.1.2)
    · rcases h3_arc i hd with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_A_from_O3 r0).2 m hm).1
    · rcases h3_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact ((zmod123_in_S_A_from_O3 r0).2 m hm).2
    · exact (zmod123_in_S_A_from_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).1)
    · exact (zmod123_in_S_A_from_O3 r0).1 _ (Or.inr (zmod123_orb_tags.2.2.1 i).2)
    · exact absurd hd (h1_empty i)
    · exact absurd (by simpa using hS_neg _ hd) (h1_empty i)
    · exact absurd hd (h7_empty i)
    · exact absurd (by simpa using hS_neg _ hd) (h7_empty i)
  · obtain ⟨s, hs⟩ := zmod123_in_S_A_from_O9 r0
    refine hkill_O6 ((2 : ZMod 123) ^ (20 - s.val) * 44)
      (fun x y h => zmod123_unit_inj_44 (zmod123_unit_inj_2pow _ (by linear_combination h)))
      S246_A S246_A_sorted S246_A_noSidon6 fun d hd => ?_
    rcases zmod123_orb_cover d (hS_nz d hd) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
    · exact hs.1 41 (Or.inl zmod123_orb_tags.1.1)
    · exact hs.1 82 (Or.inl zmod123_orb_tags.1.2)
    · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.1 i).1)
    · exact hs.1 _ (Or.inr (zmod123_orb_tags.2.1 i).2)
    · rcases h9_arc i hd with ⟨m, hm, rfl⟩; exact (hs.2 m hm).1
    · rcases h9_arc i (by simpa using hS_neg _ hd) with ⟨m, hm, rfl⟩; exact (hs.2 m hm).2
    · exact absurd hd (h1_empty i)
    · exact absurd (by simpa using hS_neg _ hd) (h1_empty i)
    · exact absurd hd (h7_empty i)
    · exact absurd (by simpa using hS_neg _ hd) (h7_empty i)

private lemma orb_decomp_123 (S : Finset (ZMod 123))
    (hS_nz : ∀ x ∈ S, x ≠ 0) (hS_neg : ∀ x ∈ S, -x ∈ S) :
    let n41 : ℕ := if (41 : ZMod 123) ∈ S then 1 else 0;
    let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S);
    let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S);
    let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S);
    let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S);
    (#S = 2 * n41 +
          2 * #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) +
          2 * #(Finset.univ.filter fun i : ZMod 10 => c9 i = true) +
          2 * #(Finset.univ.filter fun i : ZMod 20 => c1 i = true) +
          2 * #(Finset.univ.filter fun i : ZMod 20 => c7 i = true)) ∧
    (#(S.filter fun x => x.val % 3 = 0) =
          2 * #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) +
          2 * #(Finset.univ.filter fun i : ZMod 10 => c9 i = true)) ∧
    (#(S.filter fun x => 2 * x ∉ S) =
          2 * (#(Finset.univ.filter fun i : ZMod 10 => c3 i = true ∧ c3 (i + 1) = false) +
               #(Finset.univ.filter fun i : ZMod 10 => c9 i = true ∧ c9 (i + 1) = false) +
               #(Finset.univ.filter fun i : ZMod 20 => c1 i = true ∧ c1 (i + 1) = false) +
               #(Finset.univ.filter fun i : ZMod 20 => c7 i = true ∧ c7 (i + 1) = false))) := by
  classical
  dsimp only
  let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S)
  let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S)
  let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S)
  let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S)
  let T3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true
  let T9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true
  let T1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true
  let T7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true
  let Ex3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true ∧ c3 (i + 1) = false
  let Ex9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true ∧ c9 (i + 1) = false
  let Ex1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true ∧ c1 (i + 1) = false
  let Ex7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true ∧ c7 (i + 1) = false
  have hS3_c : #(S.filter fun x => orbTag123 x = 2) = 2 * #T3 := by
    let A1 := T3.image fun i => 3 * (2 : ZMod 123) ^ i.val
    let A2 := T3.image fun i => -(3 * (2 : ZMod 123) ^ i.val)
    have heq : (S.filter fun x => orbTag123 x = 2) = A1 ∪ A2 := by
      ext x; simp only [A1, A2, T3, c3, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, ht⟩; rcases zmod123_tag2_iff x ht with ⟨i, rfl | rfl⟩
        left; exact ⟨i, hx, rfl⟩; right; exact ⟨i, by simpa using hS_neg _ hx, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact ⟨hi, (zmod123_orb_tags.2.1 i).1⟩; exact ⟨hS_neg _ hi, (zmod123_orb_tags.2.1 i).2⟩
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
        rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_O3_inj i j).2 h.symm),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_O3_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_O3_inj i j).1 (neg_injective h))]; ring
  have hS9_c : #(S.filter fun x => orbTag123 x = 3) = 2 * #T9 := by
    let A1 := T9.image fun i => 9 * (2 : ZMod 123) ^ i.val
    let A2 := T9.image fun i => -(9 * (2 : ZMod 123) ^ i.val)
    have heq : (S.filter fun x => orbTag123 x = 3) = A1 ∪ A2 := by
      ext x; simp only [A1, A2, T9, c9, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, ht⟩; rcases zmod123_tag3_iff x ht with ⟨i, rfl | rfl⟩
        left; exact ⟨i, hx, rfl⟩; right; exact ⟨i, by simpa using hS_neg _ hx, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact ⟨hi, (zmod123_orb_tags.2.2.1 i).1⟩; exact ⟨hS_neg _ hi, (zmod123_orb_tags.2.2.1 i).2⟩
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
        rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_O9_inj i j).2 h.symm),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_O9_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_O9_inj i j).1 (neg_injective h))]; ring
  have hS1_c : #(S.filter fun x => orbTag123 x = 4) = 2 * #T1 := by
    let A1 := T1.image fun i => (2 : ZMod 123) ^ i.val
    let A2 := T1.image fun i => -((2 : ZMod 123) ^ i.val)
    have heq : (S.filter fun x => orbTag123 x = 4) = A1 ∪ A2 := by
      ext x; simp only [A1, A2, T1, c1, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, ht⟩; rcases zmod123_tag4_iff x ht with ⟨i, rfl | rfl⟩
        left; exact ⟨i, hx, rfl⟩; right; exact ⟨i, by simpa using hS_neg _ hx, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact ⟨hi, (zmod123_orb_tags.2.2.2.1 i).1⟩; exact ⟨hS_neg _ hi, (zmod123_orb_tags.2.2.2.1 i).2⟩
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
        rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_P1_inj i j).2 h.symm),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_P1_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_P1_inj i j).1 (neg_injective h))]; ring
  have hS7_c : #(S.filter fun x => orbTag123 x = 5) = 2 * #T7 := by
    let A1 := T7.image fun i => 7 * (2 : ZMod 123) ^ i.val
    let A2 := T7.image fun i => -(7 * (2 : ZMod 123) ^ i.val)
    have heq : (S.filter fun x => orbTag123 x = 5) = A1 ∪ A2 := by
      ext x; simp only [A1, A2, T7, c7, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hx, ht⟩; rcases zmod123_tag5_iff x ht with ⟨i, rfl | rfl⟩
        left; exact ⟨i, hx, rfl⟩; right; exact ⟨i, by simpa using hS_neg _ hx, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact ⟨hi, (zmod123_orb_tags.2.2.2.2 i).1⟩; exact ⟨hS_neg _ hi, (zmod123_orb_tags.2.2.2.2 i).2⟩
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
        rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_P7_inj i j).2 h.symm),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_P7_inj i j).1 h),
      Finset.card_image_of_injective _ (fun i j h => (zmod123_P7_inj i j).1 (neg_injective h))]; ring
  have hS41_c : #(S.filter fun x => orbTag123 x = 1) = 2 * (if (41 : ZMod 123) ∈ S then 1 else 0) := by
    by_cases h41 : (41 : ZMod 123) ∈ S
    · have heq : (S.filter fun x => orbTag123 x = 1) = {41, 82} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ht⟩; exact zmod123_tag1_iff x ht
        · rintro (rfl | rfl); exact ⟨h41, zmod123_orb_tags.1.1⟩
          exact ⟨by rw [show (82 : ZMod 123) = -41 by decide]; exact hS_neg 41 h41, zmod123_orb_tags.1.2⟩
      rw [heq, if_pos h41]; decide
    · have heq : (S.filter fun x => orbTag123 x = 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        rcases zmod123_tag1_iff x (Finset.mem_filter.1 hx).2 with rfl | rfl
        · exact h41 (Finset.mem_filter.1 hx).1
        · exact h41 (by have := hS_neg 82 (Finset.mem_filter.1 hx).1; rw [show -(82 : ZMod 123) = 41 by decide] at this; exact this)
      rw [heq, if_neg h41]; simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ x ∈ S,
        ((if orbTag123 x = 1 then (1 : ℕ) else 0) + (if orbTag123 x = 2 then 1 else 0) +
         (if orbTag123 x = 3 then 1 else 0) + (if orbTag123 x = 4 then 1 else 0) +
         (if orbTag123 x = 5 then 1 else 0)) = 1 := fun x hx => by
      rcases zmod123_tag_range x (hS_nz x hx) with h | h | h | h | h <;> simp [h]
    have h2 := Finset.sum_congr rfl h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h2
    change #S = 2 * (if (41 : ZMod 123) ∈ S then 1 else 0) + 2 * #T3 + 2 * #T9 + 2 * #T1 + 2 * #T7
    omega
  · have heq : (S.filter fun x => x.val % 3 = 0) = (S.filter fun x => orbTag123 x = 2) ∪ (S.filter fun x => orbTag123 x = 3) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hm3⟩; rcases (zmod123_mod3_tag x (hS_nz x hx)).1 hm3 with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩); exact ⟨hx, (zmod123_mod3_tag x (hS_nz x hx)).2 (Or.inl h)⟩; exact ⟨hx, (zmod123_mod3_tag x (hS_nz x hx)).2 (Or.inr h)⟩
    have hd : Disjoint (S.filter fun x => orbTag123 x = 2) (S.filter fun x => orbTag123 x = 3) :=
      Finset.disjoint_left.2 fun x h1 h2 => by have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    rw [heq, Finset.card_union_of_disjoint hd, hS3_c, hS9_c]
  · let E3 := Ex3.image (fun i => 3 * (2 : ZMod 123) ^ i.val) ∪ Ex3.image (fun i => -(3 * (2 : ZMod 123) ^ i.val))
    let E9 := Ex9.image (fun i => 9 * (2 : ZMod 123) ^ i.val) ∪ Ex9.image (fun i => -(9 * (2 : ZMod 123) ^ i.val))
    let E1 := Ex1.image (fun i => (2 : ZMod 123) ^ i.val) ∪ Ex1.image (fun i => -((2 : ZMod 123) ^ i.val))
    let E7 := Ex7.image (fun i => 7 * (2 : ZMod 123) ^ i.val) ∪ Ex7.image (fun i => -(7 * (2 : ZMod 123) ^ i.val))
    have hcov : (S.filter fun x => 2 * x ∉ S) = (E3 ∪ E9) ∪ (E1 ∪ E7) := by
      ext x
      have h41_2 : (2 : ZMod 123) * 41 = -41 ∧ (2 : ZMod 123) * 82 = -82 := by decide
      simp only [Finset.mem_filter, Finset.mem_union, E3, E9, E1, E7, Ex3, Ex9, Ex1, Ex7, c3, c9, c1, c7,
        Finset.mem_image, Finset.mem_univ, true_and, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hx, h2not⟩
        rcases zmod123_orb_cover x (hS_nz x hx) with (rfl | rfl) | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
        · exact absurd (h41_2.1 ▸ hS_neg 41 hx) h2not
        · exact absurd (h41_2.2 ▸ hS_neg 82 hx) h2not
        · left; left; left; refine ⟨i, ⟨hx, fun h1 => h2not ?_⟩, rfl⟩
          rcases (zmod123_mul2_steps.1 i).1 with heq | heq <;> rw [heq]; exact h1; exact hS_neg _ h1
        · left; left; right; refine ⟨i, ⟨by simpa using hS_neg _ hx, fun h1 => h2not ?_⟩, rfl⟩
          rw [mul_neg]; rcases (zmod123_mul2_steps.1 i).1 with heq | heq <;> rw [heq]; exact hS_neg _ h1; simpa using h1
        · left; right; left; refine ⟨i, ⟨hx, fun h1 => h2not ?_⟩, rfl⟩
          rcases (zmod123_mul2_steps.1 i).2 with heq | heq <;> rw [heq]; exact h1; exact hS_neg _ h1
        · left; right; right; refine ⟨i, ⟨by simpa using hS_neg _ hx, fun h1 => h2not ?_⟩, rfl⟩
          rw [mul_neg]; rcases (zmod123_mul2_steps.1 i).2 with heq | heq <;> rw [heq]; exact hS_neg _ h1; simpa using h1
        · right; left; left; exact ⟨i, ⟨hx, fun h1 => h2not (by rw [(zmod123_mul2_steps.2 i).1]; exact h1)⟩, rfl⟩
        · right; left; right; exact ⟨i, ⟨by simpa using hS_neg _ hx, fun h1 => h2not (by rw [mul_neg, (zmod123_mul2_steps.2 i).1]; exact hS_neg _ h1)⟩, rfl⟩
        · right; right; left; exact ⟨i, ⟨hx, fun h1 => h2not (by rw [(zmod123_mul2_steps.2 i).2]; exact h1)⟩, rfl⟩
        · right; right; right; exact ⟨i, ⟨by simpa using hS_neg _ hx, fun h1 => h2not (by rw [mul_neg, (zmod123_mul2_steps.2 i).2]; exact hS_neg _ h1)⟩, rfl⟩
      · rintro (((⟨i, ⟨ht, hf⟩, rfl⟩ | ⟨i, ⟨ht, hf⟩, rfl⟩) | (⟨i, ⟨ht, hf⟩, rfl⟩ | ⟨i, ⟨ht, hf⟩, rfl⟩)) |
                ((⟨i, ⟨ht, hf⟩, rfl⟩ | ⟨i, ⟨ht, hf⟩, rfl⟩) | (⟨i, ⟨ht, hf⟩, rfl⟩ | ⟨i, ⟨ht, hf⟩, rfl⟩)))
        · refine ⟨ht, fun h2 => ?_⟩; rcases (zmod123_mul2_steps.1 i).1 with heq | heq <;> rw [heq] at h2; exact hf h2; exact hf (by simpa using hS_neg _ h2)
        · refine ⟨hS_neg _ ht, fun h2 => ?_⟩; have h2' : 2 * (3 * (2 : ZMod 123) ^ i.val) ∈ S := by simpa [mul_neg] using hS_neg _ h2
          rcases (zmod123_mul2_steps.1 i).1 with heq | heq <;> rw [heq] at h2'; exact hf h2'; exact hf (by simpa using hS_neg _ h2')
        · refine ⟨ht, fun h2 => ?_⟩; rcases (zmod123_mul2_steps.1 i).2 with heq | heq <;> rw [heq] at h2; exact hf h2; exact hf (by simpa using hS_neg _ h2)
        · refine ⟨hS_neg _ ht, fun h2 => ?_⟩; have h2' : 2 * (9 * (2 : ZMod 123) ^ i.val) ∈ S := by simpa [mul_neg] using hS_neg _ h2
          rcases (zmod123_mul2_steps.1 i).2 with heq | heq <;> rw [heq] at h2'; exact hf h2'; exact hf (by simpa using hS_neg _ h2')
        · exact ⟨ht, fun h2 => hf (by rwa [(zmod123_mul2_steps.2 i).1] at h2)⟩
        · exact ⟨hS_neg _ ht, fun h2 => hf (by have := hS_neg _ h2; simpa [mul_neg, (zmod123_mul2_steps.2 i).1] using this)⟩
        · exact ⟨ht, fun h2 => hf (by rwa [(zmod123_mul2_steps.2 i).2] at h2)⟩
        · exact ⟨hS_neg _ ht, fun h2 => hf (by have := hS_neg _ h2; simpa [mul_neg, (zmod123_mul2_steps.2 i).2] using this)⟩
    have htagE : (∀ x ∈ E3, orbTag123 x = 2) ∧ (∀ x ∈ E9, orbTag123 x = 3) ∧
                 (∀ x ∈ E1, orbTag123 x = 4) ∧ (∀ x ∈ E7, orbTag123 x = 5) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        exact (zmod123_orb_tags.2.1 i).1; exact (zmod123_orb_tags.2.1 i).2
      · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        exact (zmod123_orb_tags.2.2.1 i).1; exact (zmod123_orb_tags.2.2.1 i).2
      · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        exact (zmod123_orb_tags.2.2.2.1 i).1; exact (zmod123_orb_tags.2.2.2.1 i).2
      · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_image.1 h with ⟨i, _, rfl⟩
        exact (zmod123_orb_tags.2.2.2.2 i).1; exact (zmod123_orb_tags.2.2.2.2 i).2
    have hE3_c : #E3 = 2 * #Ex3 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
          rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_O3_inj i j).2 h.symm),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_O3_inj i j).1 h),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_O3_inj i j).1 (neg_injective h))]; ring
    have hE9_c : #E9 = 2 * #Ex9 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
          rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_O9_inj i j).2 h.symm),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_O9_inj i j).1 h),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_O9_inj i j).1 (neg_injective h))]; ring
    have hE1_c : #E1 = 2 * #Ex1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
          rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_P1_inj i j).2 h.symm),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_P1_inj i j).1 h),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_P1_inj i j).1 (neg_injective h))]; ring
    have hE7_c : #E7 = 2 * #Ex7 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => by
          rcases Finset.mem_image.1 h1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨j, _, h⟩; exact (zmod123_P7_inj i j).2 h.symm),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_P7_inj i j).1 h),
        Finset.card_image_of_injective _ (fun i j h => (zmod123_P7_inj i j).1 (neg_injective h))]; ring
    have hd39 : Disjoint E3 E9 := Finset.disjoint_left.2 fun x h1 h2 => by have := htagE.1 x h1; have := htagE.2.1 x h2; omega
    have hd17 : Disjoint E1 E7 := Finset.disjoint_left.2 fun x h1 h2 => by have := htagE.2.2.1 x h1; have := htagE.2.2.2 x h2; omega
    have hdAll : Disjoint (E3 ∪ E9) (E1 ∪ E7) := Finset.disjoint_left.2 fun x h1 h2 => by
      have a : orbTag123 x ≤ 3 := by rcases Finset.mem_union.1 h1 with h | h; have := htagE.1 x h; omega; have := htagE.2.1 x h; omega
      have b : 4 ≤ orbTag123 x := by rcases Finset.mem_union.1 h2 with h | h; have := htagE.2.2.1 x h; omega; have := htagE.2.2.2 x h; omega
      omega
    rw [hcov, Finset.card_union_of_disjoint hdAll, Finset.card_union_of_disjoint hd39,
      Finset.card_union_of_disjoint hd17, hE3_c, hE9_c, hE1_c, hE7_c]; ring

private lemma no_dead_card_le_exits_123 (S : Finset (ZMod 123)) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hno2 : ∀ x ∈ S, 2 * x ∈ S → 2 * (2 * x) ∈ S) :
    let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S)
    let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S)
    let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S)
    let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S)
    (#(Finset.univ.filter fun i : ZMod 10 => c3 i = true) = 10 ∨
     #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) ≤ #(Finset.univ.filter fun i : ZMod 10 => c3 i = true ∧ c3 (i + 1) = false)) ∧
    (#(Finset.univ.filter fun i : ZMod 10 => c9 i = true) = 10 ∨
     #(Finset.univ.filter fun i : ZMod 10 => c9 i = true) ≤ #(Finset.univ.filter fun i : ZMod 10 => c9 i = true ∧ c9 (i + 1) = false)) ∧
    (#(Finset.univ.filter fun i : ZMod 20 => c1 i = true) = 20 ∨
     #(Finset.univ.filter fun i : ZMod 20 => c1 i = true) ≤ #(Finset.univ.filter fun i : ZMod 20 => c1 i = true ∧ c1 (i + 1) = false)) ∧
    (#(Finset.univ.filter fun i : ZMod 20 => c7 i = true) = 20 ∨
     #(Finset.univ.filter fun i : ZMod 20 => c7 i = true) ≤ #(Finset.univ.filter fun i : ZMod 20 => c7 i = true ∧ c7 (i + 1) = false)) := by
  classical
  dsimp only
  let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S)
  let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S)
  let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S)
  let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S)
  have h3_le : #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have h9_le : #(Finset.univ.filter fun i : ZMod 10 => c9 i = true) ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have h1_le : #(Finset.univ.filter fun i : ZMod 20 => c1 i = true) ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have h7_le : #(Finset.univ.filter fun i : ZMod 20 => c7 i = true) ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) < 10
    · right; refine card_le_exits_of_no_dead c3 h ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
      have hx : 3 * (2 : ZMod 123) ^ i.val ∈ S := of_decide_eq_true h0
      have h1' : 3 * (2 : ZMod 123) ^ (i + 1).val ∈ S := of_decide_eq_true h1
      have h2' : 3 * (2 : ZMod 123) ^ (i + 2).val ∉ S := of_decide_eq_false h2
      have h2x : 2 * (3 * (2 : ZMod 123) ^ i.val) ∈ S := by
        rcases (zmod123_mul2_steps.1 i).1 with heq | heq <;> rw [heq]; exact h1'; exact hS_neg _ h1'
      have h4x := hno2 _ hx h2x
      rcases (zmod123_mul2_steps.1 i).1 with heq1 | heq1
      · rw [heq1] at h4x
        rcases (zmod123_mul2_steps.1 (i + 1)).1 with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4x
        exact h2' h4x; exact h2' (by simpa using hS_neg _ h4x)
      · rw [heq1, mul_neg] at h4x
        have h4x' : 2 * (3 * (2 : ZMod 123) ^ (i + 1).val) ∈ S := by simpa using hS_neg _ h4x
        rcases (zmod123_mul2_steps.1 (i + 1)).1 with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4x'
        exact h2' h4x'; exact h2' (by simpa using hS_neg _ h4x')
    · left; change #(Finset.univ.filter fun i : ZMod 10 => c3 i = true) = 10; omega
  · by_cases h : #(Finset.univ.filter fun i : ZMod 10 => c9 i = true) < 10
    · right; refine card_le_exits_of_no_dead c9 h ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
      have hx : 9 * (2 : ZMod 123) ^ i.val ∈ S := of_decide_eq_true h0
      have h1' : 9 * (2 : ZMod 123) ^ (i + 1).val ∈ S := of_decide_eq_true h1
      have h2' : 9 * (2 : ZMod 123) ^ (i + 2).val ∉ S := of_decide_eq_false h2
      have h2x : 2 * (9 * (2 : ZMod 123) ^ i.val) ∈ S := by
        rcases (zmod123_mul2_steps.1 i).2 with heq | heq <;> rw [heq]; exact h1'; exact hS_neg _ h1'
      have h4x := hno2 _ hx h2x
      rcases (zmod123_mul2_steps.1 i).2 with heq1 | heq1
      · rw [heq1] at h4x
        rcases (zmod123_mul2_steps.1 (i + 1)).2 with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4x
        exact h2' h4x; exact h2' (by simpa using hS_neg _ h4x)
      · rw [heq1, mul_neg] at h4x
        have h4x' : 2 * (9 * (2 : ZMod 123) ^ (i + 1).val) ∈ S := by simpa using hS_neg _ h4x
        rcases (zmod123_mul2_steps.1 (i + 1)).2 with heq2 | heq2 <;> rw [show i + 1 + 1 = i + 2 by ring] at heq2 <;> rw [heq2] at h4x'
        exact h2' h4x'; exact h2' (by simpa using hS_neg _ h4x')
    · left; change #(Finset.univ.filter fun i : ZMod 10 => c9 i = true) = 10; omega
  · by_cases h : #(Finset.univ.filter fun i : ZMod 20 => c1 i = true) < 20
    · right; refine card_le_exits_of_no_dead c1 h ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
      have hx : (2 : ZMod 123) ^ i.val ∈ S := of_decide_eq_true h0
      have h1' : (2 : ZMod 123) ^ (i + 1).val ∈ S := of_decide_eq_true h1
      have h2' : (2 : ZMod 123) ^ (i + 2).val ∉ S := of_decide_eq_false h2
      have h4x := hno2 _ hx (by rw [(zmod123_mul2_steps.2 i).1]; exact h1')
      rw [(zmod123_mul2_steps.2 i).1, (zmod123_mul2_steps.2 (i + 1)).1, show i + 1 + 1 = i + 2 by ring] at h4x
      exact h2' h4x
    · left; change #(Finset.univ.filter fun i : ZMod 20 => c1 i = true) = 20; omega
  · by_cases h : #(Finset.univ.filter fun i : ZMod 20 => c7 i = true) < 20
    · right; refine card_le_exits_of_no_dead c7 h ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rcases (Finset.mem_filter.1 hi).2 with ⟨h0, h1, h2⟩
      have hx : 7 * (2 : ZMod 123) ^ i.val ∈ S := of_decide_eq_true h0
      have h1' : 7 * (2 : ZMod 123) ^ (i + 1).val ∈ S := of_decide_eq_true h1
      have h2' : 7 * (2 : ZMod 123) ^ (i + 2).val ∉ S := of_decide_eq_false h2
      have h4x := hno2 _ hx (by rw [(zmod123_mul2_steps.2 i).2]; exact h1')
      rw [(zmod123_mul2_steps.2 i).2, (zmod123_mul2_steps.2 (i + 1)).2, show i + 1 + 1 = i + 2 by ring] at h4x
      exact h2' h4x
    · left; change #(Finset.univ.filter fun i : ZMod 20 => c7 i = true) = 20; omega

private lemma no_valid_246_e2_o6_ex2 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 246)))
    (hA : #A = 8)
    (hE2 : #(A.filter fun a => a.val % 2 = 0) = 2)
    (hO6 : #(A.filter fun a => a.val % 2 = 1) = 6)
    (hUod0 : #((A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1) ∩
               (A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)) = 0)
    (S : Finset (ZMod 123))
    (hS_eq : S = (A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0).image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123))
    (hS_card : #S = 32) (hS_nz : ∀ x ∈ S, x ≠ 0) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hEx_eq2 : #(S.filter fun x => 2 * x ∉ S) = 4)
    (hkill_O6 : ∀ (u : ZMod 123), Function.Injective (fun x : ZMod 123 => u * x) →
      ∀ (L : List Nat), L.Pairwise (· < ·) → checkNoSidon 123 L 6 = true →
      (∀ d ∈ S, (u * d).val ∈ L) → False) : False := by
  classical
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
  let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  let O0 := O.filter fun a => a.val % 3 = 0
  let O1 := O.filter fun a => a.val % 3 = 1
  let O2 := O.filter fun a => a.val % 3 = 2
  let E0 := E.filter fun a => a.val % 3 = 0
  let E1 := E.filter fun a => a.val % 3 = 1
  let E2 := E.filter fun a => a.val % 3 = 2
  have hO_m3_sum : #O0 + #O1 + #O2 = 6 := by
    have h1 : ∀ a ∈ O, ((if a.val % 3 = 0 then (1 : ℕ) else 0) + (if a.val % 3 = 1 then 1 else 0) +
        (if a.val % 3 = 2 then 1 else 0)) = 1 := fun a _ => by have := Nat.mod_lt a.val (by omega : 0 < 3); split_ifs <;> omega
    have h2 := Finset.sum_congr rfl h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h2
    rw [hO6] at h2; exact h2
  have hE_m3_sum : #E0 + #E1 + #E2 = 2 := by
    have h1 : ∀ a ∈ E, ((if a.val % 3 = 0 then (1 : ℕ) else 0) + (if a.val % 3 = 1 then 1 else 0) +
        (if a.val % 3 = 2 then 1 else 0)) = 1 := fun a _ => by have := Nat.mod_lt a.val (by omega : 0 < 3); split_ifs <;> omega
    have h2 := Finset.sum_congr rfl h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h2
    rw [hE2] at h2; exact h2
  have hinj_diff : Set.InjOn (fun p : ZMod 246 × ZMod 246 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq; exact Prod.ext h.1 h.2
  have hS_inj : Set.InjOn (fun p : ZMod 246 × ZMod 246 => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123)) (P_ev : Set _) := by
    intro p hp q hq heq
    have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp); have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    exact hinj_diff hp'.1 hq'.1 (halve_even_inj (M := 123) (by omega) hp'.2 hq'.2 heq)
  have hPev3_eq_S3 : #(P_ev.filter fun p => (p.1 - p.2).val % 3 = 0) = #(S.filter fun x => x.val % 3 = 0) := by
    have heq : (S.filter fun x => x.val % 3 = 0) =
        (P_ev.filter fun p => (p.1 - p.2).val % 3 = 0).image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123) := by
      ext x; simp only [hS_eq, P_ev, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hm3⟩; exact ⟨p, ⟨hp, (halve_m3_246 _ hp.2).1 hm3⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hm3⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (halve_m3_246 _ hp.2).2 hm3⟩
    rw [heq, Finset.card_image_of_injOn (hS_inj.mono (Finset.filter_subset _ _))]
  have hPev_32 : #P_ev = 32 := by
    have h1 := hS_card; rw [hS_eq, Finset.card_image_of_injOn hS_inj] at h1; exact h1
  have hPod_24 : #P_od = 24 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) (fun p => (p.1 - p.2).val % 2 = 0)
    have h2 : A.offDiag.filter (fun p => ¬ (p.1 - p.2).val % 2 = 0) = P_od := by
      ext p; simp only [P_od, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    change #P_ev + #(A.offDiag.filter fun p => ¬ (p.1 - p.2).val % 2 = 0) = #A.offDiag at h1
    rw [h2, Finset.offDiag_card, hA, hPev_32] at h1; omega
  have hS3_formula : #(S.filter fun x => x.val % 3 = 0) =
      #O0 * (#O0 - 1) + #O1 * (#O1 - 1) + #O2 * (#O2 - 1) + #E0 * (#E0 - 1) + #E1 * (#E1 - 1) + #E2 * (#E2 - 1) := by
    rw [← hPev3_eq_S3]
    have hu : (P_ev.filter fun p => (p.1 - p.2).val % 3 = 0) =
        ((O0.offDiag ∪ O1.offDiag) ∪ O2.offDiag) ∪ ((E0.offDiag ∪ E1.offDiag) ∪ E2.offDiag) := by
      ext ⟨x, y⟩
      simp only [P_ev, O0, O1, O2, E0, E1, E2, O, E, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
      have hm3 := mod3_sub_246 x y
      constructor
      · rintro ⟨⟨⟨hx, hy, hne⟩, hev⟩, h3⟩
        rw [val_sub_mod_two (by omega) (by omega)] at hev
        rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
        rcases (show x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 by omega) with h | h | h
        · exact Or.inr (Or.inl (Or.inl ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩))
        · exact Or.inr (Or.inr ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩))
        · exact Or.inl (Or.inr ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩, hne⟩)
      · rintro (((⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩ | ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩) |
                 ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩) |
                ((⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩ | ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩) |
                 ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩, hne⟩)) <;>
        exact ⟨⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩, by omega⟩
    have hdO01 : Disjoint O0.offDiag O1.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    have hdO012 : Disjoint (O0.offDiag ∪ O1.offDiag) O2.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      rcases Finset.mem_union.1 h1 with h | h <;> have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).2 <;> omega
    have hdE01 : Disjoint E0.offDiag E1.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    have hdE012 : Disjoint (E0.offDiag ∪ E1.offDiag) E2.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      rcases Finset.mem_union.1 h1 with h | h <;> have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).2 <;> omega
    have hdOE : Disjoint ((O0.offDiag ∪ O1.offDiag) ∪ O2.offDiag) ((E0.offDiag ∪ E1.offDiag) ∪ E2.offDiag) :=
      Finset.disjoint_left.2 fun p h1 h2 => by
        have a : p.1.val % 2 = 1 := by
          rcases Finset.mem_union.1 h1 with h | h
          · rcases Finset.mem_union.1 h with h' | h' <;> exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_offDiag.1 h').1).1).2
          · exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).1).2
        have b : p.1.val % 2 = 0 := by
          rcases Finset.mem_union.1 h2 with h | h
          · rcases Finset.mem_union.1 h with h' | h' <;> exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_offDiag.1 h').1).1).2
          · exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).1).2
        omega
    rw [hu, Finset.card_union_of_disjoint hdOE, Finset.card_union_of_disjoint hdO012, Finset.card_union_of_disjoint hdO01,
      Finset.card_union_of_disjoint hdE012, Finset.card_union_of_disjoint hdE01,
      Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card]
    have hmul : ∀ n : ℕ, n * n - n = n * (n - 1) := fun n => by cases n <;> simp [Nat.mul_succ]
    rw [hmul #O0, hmul #O1, hmul #O2, hmul #E0, hmul #E1, hmul #E2]; ring
  have hPod_m3 : #(P_od.filter fun p => (p.1 - p.2).val % 3 = 0) = 2 * (#O0 * #E0 + #O1 * #E1 + #O2 * #E2) := by
    have hu : (P_od.filter fun p => (p.1 - p.2).val % 3 = 0) =
        ((O0 ×ˢ E0) ∪ (E0 ×ˢ O0)) ∪ (((O1 ×ˢ E1) ∪ (E1 ×ˢ O1)) ∪ ((O2 ×ˢ E2) ∪ (E2 ×ˢ O2))) := by
      ext ⟨x, y⟩
      simp only [P_od, O0, O1, O2, E0, E1, E2, O, E, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
      have hm3 := mod3_sub_246 x y
      constructor
      · rintro ⟨⟨⟨hx, hy, _⟩, hod⟩, h3⟩
        rw [val_sub_mod_two (by omega) (by omega)] at hod
        rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
        rcases (show x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 by omega) with h | h | h
        · exact Or.inl (Or.inr ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hx, hx0⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩))
        · exact Or.inl (Or.inl ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨hx, hx1⟩, h⟩, ⟨⟨hy, by omega⟩, by omega⟩⟩))
      · rintro ((⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩ | ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩) |
                ((⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩ | ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩) |
                 (⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩ | ⟨⟨⟨hx, hx2⟩, hx3⟩, ⟨⟨hy, hy2⟩, hy3⟩⟩))) <;>
        exact ⟨⟨⟨hx, hy, fun h => by subst h; omega⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩, by omega⟩
    have hdj_pair : ∀ (U V : Finset (ZMod 246)), (∀ x ∈ U, x.val % 2 = 1) → (∀ x ∈ V, x.val % 2 = 0) →
        Disjoint (U ×ˢ V) (V ×ˢ U) := fun U V hU hV => Finset.disjoint_left.2 fun p h1 h2 => by
      have a := hU p.1 (Finset.mem_product.1 h1).1; have b := hV p.1 (Finset.mem_product.1 h2).1; omega
    have hdj_r : ∀ (A1 B1 A2 B2 : Finset (ZMod 246)) (r1 r2 : ℕ), r1 ≠ r2 →
        (∀ x ∈ A1, x.val % 3 = r1) → (∀ x ∈ B1, x.val % 3 = r1) →
        (∀ x ∈ A2, x.val % 3 = r2) → (∀ x ∈ B2, x.val % 3 = r2) →
        Disjoint ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1)) ((A2 ×ˢ B2) ∪ (B2 ×ˢ A2)) := fun A1 B1 A2 B2 r1 r2 hne hA1 hB1 hA2 hB2 =>
      Finset.disjoint_left.2 fun p h1 h2 => by
        have a : p.1.val % 3 = r1 := by rcases Finset.mem_union.1 h1 with h | h; exact hA1 _ (Finset.mem_product.1 h).1; exact hB1 _ (Finset.mem_product.1 h).1
        have b : p.1.val % 3 = r2 := by rcases Finset.mem_union.1 h2 with h | h; exact hA2 _ (Finset.mem_product.1 h).1; exact hB2 _ (Finset.mem_product.1 h).1
        exact hne (a.symm.trans b)
    have hd12 := hdj_r O1 E1 O2 E2 1 2 (by omega) (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
      (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
    have hd0_12 : Disjoint ((O0 ×ˢ E0) ∪ (E0 ×ˢ O0)) (((O1 ×ˢ E1) ∪ (E1 ×ˢ O1)) ∪ ((O2 ×ˢ E2) ∪ (E2 ×ˢ O2))) :=
      Finset.disjoint_union_right.2 ⟨
        hdj_r O0 E0 O1 E1 0 1 (by omega) (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
          (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2),
        hdj_r O0 E0 O2 E2 0 2 (by omega) (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
          (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)⟩
    rw [hu, Finset.card_union_of_disjoint hd0_12, Finset.card_union_of_disjoint hd12,
      Finset.card_union_of_disjoint (hdj_pair O0 E0 (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2) (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2)),
      Finset.card_union_of_disjoint (hdj_pair O1 E1 (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2) (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2)),
      Finset.card_union_of_disjoint (hdj_pair O2 E2 (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2) (fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2)),
      Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]; ring
  have hmul2_odd_maps : ∀ (pred : ZMod 246 → Prop) [DecidablePred pred],
      (∀ x, pred (2 * x) ↔ pred x) →
      #(P_od.filter fun p => pred (p.1 - p.2)) ≤ #(P_ev.filter fun p => pred (p.1 - p.2)) := by
    intro pred _ hpr
    let S1 := P_od.filter fun p => pred (p.1 - p.2)
    let S2 := P_ev.filter fun p => pred (p.1 - p.2)
    have hsub : (S1.image fun p => 2 * (p.1 - p.2)) ⊆ S2.image fun p => p.1 - p.2 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpod, hpp⟩
      have hpo := (Finset.mem_filter.1 hpod).1
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot
        have hpos : 0 < #(P_od ∩ (A.offDiag.filter fun q => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v)) :=
          Finset.card_pos.2 ⟨p, Finset.mem_inter.2 ⟨hpod, Finset.mem_filter.2 ⟨hpo, hnot⟩⟩⟩
        change #(P_od ∩ (A.offDiag.filter fun q => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v)) = 0 at hUod0; omega
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩,
        by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, by rw [← huv]; exact (hpr _).2 hpp⟩, huv.symm⟩
    have hinj1 : Set.InjOn (fun p : ZMod 246 × ZMod 246 => 2 * (p.1 - p.2)) (S1 : Set _) := by
      intro p hp q hq heq
      have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      exact hinj_diff (Finset.mem_filter.1 hp').1 (Finset.mem_filter.1 hq').1
        (mul2_inj_same_parity_oddM (M := 123) (by omega) (by omega) (by rw [(Finset.mem_filter.1 hp').2, (Finset.mem_filter.1 hq').2]) heq)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn (hinj_diff.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))] at hc
    exact hc
  have h0_le : 2 * (#O0 * #E0 + #O1 * #E1 + #O2 * #E2) ≤ #(S.filter fun x => x.val % 3 = 0) := by
    have h1 := hmul2_odd_maps (fun x => x.val % 3 = 0) mul2_m3_246
    omega
  have hnz_le : 24 - 2 * (#O0 * #E0 + #O1 * #E1 + #O2 * #E2) ≤ 32 - #(S.filter fun x => x.val % 3 = 0) := by
    have h1 := hmul2_odd_maps (fun x => ¬ x.val % 3 = 0) (fun x => not_congr (mul2_m3_246 x))
    have h2 := Finset.card_filter_add_card_filter_not (s := P_od) (fun p => (p.1 - p.2).val % 3 = 0)
    have h3 := Finset.card_filter_add_card_filter_not (s := P_ev) (fun p => (p.1 - p.2).val % 3 = 0)
    omega
  have hnot_all : ¬ (#O0 + #E0 = 8 ∨ #O1 + #E1 = 8 ∨ #O2 + #E2 = 8) := by
    have hkill_r : ∀ (r : ℕ) (Or' Er' : Finset (ZMod 246)),
        Or' = O.filter (fun a => a.val % 3 = r) → Er' = E.filter (fun a => a.val % 3 = r) →
        #Or' + #Er' = 8 → False := by
      intro r Or' Er' hOr' hEr' h8
      refine no_all_same_mod3_246 hv hA r fun a ha => ?_
      have hsub : Or' ∪ Er' ⊆ A.filter fun x => x.val % 3 = r := by
        rw [hOr', hEr']
        exact Finset.union_subset
          (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
          (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
      have hdj : Disjoint Or' Er' := by
        rw [hOr', hEr']; exact Finset.disjoint_left.2 fun x h1 h2 => by
          have a1 := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
          have b1 := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2; omega
      have heq : A.filter (fun x => x.val % 3 = r) = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj] at this; omega)
      have hmem : a ∈ A.filter fun x => x.val % 3 = r := by rw [heq]; exact ha
      exact (Finset.mem_filter.1 hmem).2
    rintro (h8 | h8 | h8)
    · exact hkill_r 0 O0 E0 rfl rfl h8
    · exact hkill_r 1 O1 E1 rfl rfl h8
    · exact hkill_r 2 O2 E2 rfl rfl h8
  have hmc := mod3_counts_246 hO_m3_sum hE_m3_sum hnot_all (by omega) (by omega)
  have hdec := orb_decomp_123 S hS_nz hS_neg
  dsimp only at hdec
  let n41 : ℕ := if (41 : ZMod 123) ∈ S then 1 else 0
  let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S)
  let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S)
  let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S)
  let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S)
  let T3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true
  let T9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true
  let T1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true
  let T7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true
  let Ex3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true ∧ c3 (i + 1) = false
  let Ex9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true ∧ c9 (i + 1) = false
  let Ex1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true ∧ c1 (i + 1) = false
  let Ex7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true ∧ c7 (i + 1) = false
  have hS_sum : 32 = 2 * n41 + 2 * #T3 + 2 * #T9 + 2 * #T1 + 2 * #T7 := hS_card ▸ hdec.1
  have hS3_2 : #(S.filter fun x => x.val % 3 = 0) = 2 * #T3 + 2 * #T9 := hdec.2.1
  have hEx_2 : #Ex3 + #Ex9 + #Ex1 + #Ex7 = 2 := by
    have h := hdec.2.2; change #(S.filter fun x => 2 * x ∉ S) = 2 * (#Ex3 + #Ex9 + #Ex1 + #Ex7) at h; omega
  have hn41_le : n41 ≤ 1 := by simp only [n41]; split_ifs <;> omega
  have hT3_le : #T3 ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT9_le : #T9 ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT1_le : #T1 ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT7_le : #T7 ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hse0_bd : 4 ≤ #T3 + #T9 ∧ #T3 + #T9 ≤ 11 := by omega
  have hknz_pos : 1 ≤ #Ex1 + #Ex7 := by
    by_contra h0
    have h1 := card_of_zero_exits c1 (by change #Ex1 = 0; omega)
    have h7 := card_of_zero_exits c7 (by change #Ex7 = 0; omega)
    change #T1 = 0 ∨ #T1 = 20 at h1; change #T7 = 0 ∨ #T7 = 20 at h7; omega
  by_cases hbig : #T3 + #T9 = 10 ∨ #T3 + #T9 = 11
  · have hO5 : #O0 = 5 ∨ #O1 = 5 ∨ #O2 = 5 := hmc.2.2 (by omega)
    obtain ⟨C5, hC5_sub, hC5_card, hC5_m3⟩ : ∃ C5 : Finset (ZMod 246), C5 ⊆ O ∧ #C5 = 5 ∧
        ∀ x ∈ C5, ∀ y ∈ C5, (x - y).val % 3 = 0 := by
      rcases hO5 with h | h | h
      · exact ⟨O0, Finset.filter_subset _ _, h, fun x hx y hy => by
          have := mod3_sub_246 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega⟩
      · exact ⟨O1, Finset.filter_subset _ _, h, fun x hx y hy => by
          have := mod3_sub_246 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega⟩
      · exact ⟨O2, Finset.filter_subset _ _, h, fun x hx y hy => by
          have := mod3_sub_246 x y; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega⟩
    have h01 : (#T9 = 10 ∧ #T3 ≤ 1) ∨ (#T3 = 10 ∧ #T9 ≤ 1) := by
      by_cases he3 : #Ex3 = 0
      · rcases card_of_zero_exits c3 he3 with h | h <;> (change #T3 = _ at h; omega)
      · have he9 : #Ex9 = 0 := by omega
        rcases card_of_zero_exits c9 he9 with h | h <;> (change #T9 = _ at h; omega)
    have hkill_C5 : ∀ (u : ZMod 123), Function.Injective (fun x : ZMod 123 => u * x) →
        (∀ d ∈ S, d.val % 3 = 0 → (u * d).val ∈ S246_5) → False := by
      intro u hu hmem
      refine no_sidon_zmod123 hv hinj C5 (hC5_sub.trans (Finset.filter_subset _ _))
        (fun x hx => (Finset.mem_filter.1 (hC5_sub hx)).2) 5 (by omega) hC5_card u hu
        S246_5 S246_5_sorted S246_5_noSidon5 fun x hx y hy hne => ?_
      have hev : (x - y).val % 2 = 0 := by
        rw [val_sub_mod_two (by omega) (by omega)]
        have := (Finset.mem_filter.1 (hC5_sub hx)).2; have := (Finset.mem_filter.1 (hC5_sub hy)).2; omega
      have hdS : (((x - y).val / 2 : ℕ) : ZMod 123) ∈ S := by
        rw [hS_eq]
        exact Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
          ⟨(Finset.mem_filter.1 (hC5_sub hx)).1, (Finset.mem_filter.1 (hC5_sub hy)).1, hne⟩, hev⟩, rfl⟩
      exact hmem _ hdS ((halve_m3_246 _ hev).2 (hC5_m3 x hx y hy))
    rcases h01 with ⟨_, hT3_le1⟩ | ⟨_, hT9_le1⟩
    · obtain ⟨r0, hr0⟩ : ∃ r0 : ZMod 10, ∀ i : ZMod 10, c3 i = true → i = r0 := by
        by_cases h0 : #T3 = 0
        · exact ⟨0, fun i hi => by have : 0 < #T3 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩; omega⟩
        · obtain ⟨r0, hr0⟩ := Finset.card_pos.1 (by omega : 0 < #T3)
          exact ⟨r0, fun i hi => Finset.card_le_one.1 hT3_le1 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) r0 hr0⟩
      refine hkill_C5 ((2 : ZMod 123) ^ (20 - r0.val)) (zmod123_unit_inj_2pow _) fun d hd hm3 => ?_
      rcases (zmod123_mod3_tag d (hS_nz d hd)).1 hm3 with ht2 | ht3
      · rcases zmod123_tag2_iff d ht2 with ⟨i, rfl | rfl⟩
        · rw [hr0 i (decide_eq_true hd)]; exact (zmod123_in_S5_O9_plus_O3 r0).2.1
        · rw [hr0 i (decide_eq_true (by simpa using hS_neg _ hd))]; exact (zmod123_in_S5_O9_plus_O3 r0).2.2
      · exact (zmod123_in_S5_O9_plus_O3 r0).1 d ht3
    · obtain ⟨r0, hr0⟩ : ∃ r0 : ZMod 10, ∀ i : ZMod 10, c9 i = true → i = r0 := by
        by_cases h0 : #T9 = 0
        · exact ⟨0, fun i hi => by have : 0 < #T9 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩; omega⟩
        · obtain ⟨r0, hr0⟩ := Finset.card_pos.1 (by omega : 0 < #T9)
          exact ⟨r0, fun i hi => Finset.card_le_one.1 hT9_le1 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) r0 hr0⟩
      obtain ⟨s, hs⟩ := zmod123_in_S5_O3_plus_O9 r0
      refine hkill_C5 ((2 : ZMod 123) ^ (20 - s.val) * 44)
        (fun x y h => zmod123_unit_inj_44 (zmod123_unit_inj_2pow _ (by linear_combination h))) fun d hd hm3 => ?_
      rcases (zmod123_mod3_tag d (hS_nz d hd)).1 hm3 with ht2 | ht3
      · exact hs.1 d ht2
      · rcases zmod123_tag3_iff d ht3 with ⟨i, rfl | rfl⟩
        · rw [hr0 i (decide_eq_true hd)]; exact hs.2.1
        · rw [hr0 i (decide_eq_true (by simpa using hS_neg _ hd))]; exact hs.2.2
  · have hk0_pos : 1 ≤ #Ex3 + #Ex9 := by
      by_contra h0
      have h3 := card_of_zero_exits c3 (by change #Ex3 = 0; omega)
      have h9 := card_of_zero_exits c9 (by change #Ex9 = 0; omega)
      change #T3 = 0 ∨ #T3 = 10 at h3; change #T9 = 0 ∨ #T9 = 10 at h9; omega
    have h39_one : (∀ i : ZMod 10, 9 * (2 : ZMod 123) ^ i.val ∉ S) ∨ (∀ i : ZMod 10, 3 * (2 : ZMod 123) ^ i.val ∉ S) := by
      have h39c : #T9 = 0 ∨ #T3 = 0 := by
        by_cases he3 : #Ex3 = 0
        · rcases card_of_zero_exits c3 he3 with h | h <;> (change #T3 = _ at h; omega)
        · have he9 : #Ex9 = 0 := by omega
          rcases card_of_zero_exits c9 he9 with h | h <;> (change #T9 = _ at h; omega)
      rcases h39c with h90 | h30
      · left; intro i hi; have : 0 < #T9 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega
      · right; intro i hi; have : 0 < #T3 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega
    have h17_one : (#Ex1 = 1 ∧ #T7 = 0 ∧ 0 < #T1 ∧ #T1 ≤ 12) ∨ (#Ex7 = 1 ∧ #T1 = 0 ∧ 0 < #T7 ∧ #T7 ≤ 12) := by
      by_cases he1 : #Ex1 = 0
      · rcases card_of_zero_exits c1 he1 with h | h <;> (change #T1 = _ at h; omega)
      · have he7 : #Ex7 = 0 := by omega
        rcases card_of_zero_exits c7 he7 with h | h <;> (change #T7 = _ at h; omega)
    apply kill_P1P7_arc_246 hS_nz hS_neg hkill_O6 h39_one
    rcases h17_one with ⟨he1, hT7_0, hT1_pos, hT1_le12⟩ | ⟨he7, hT1_0, hT7_pos, hT7_le12⟩
    · obtain ⟨r0, hr0⟩ := arc_of_period c1 hT1_pos (by change #T1 < 20; omega) (by change #Ex1 ≤ 1; omega)
      left; refine ⟨r0, fun i hi => ?_, fun i hi => by
        have : 0 < #T7 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega⟩
      rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T1 at hm; exact ⟨m, by omega, rfl⟩
    · obtain ⟨r0, hr0⟩ := arc_of_period c7 hT7_pos (by change #T7 < 20; omega) (by change #Ex7 ≤ 1; omega)
      right; refine ⟨r0, fun i hi => ?_, fun i hi => by
        have : 0 < #T1 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega⟩
      rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T7 at hm; exact ⟨m, by omega, rfl⟩

private lemma no_valid_246_e2_o6 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 246)))
    (hA : #A = 8)
    (hE2 : #(A.filter fun a => a.val % 2 = 0) = 2)
    (hO6 : #(A.filter fun a => a.val % 2 = 1) = 6)
    (hM' : 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤ 24) : False := by
  classical
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Dead_ord := A.offDiag.filter fun p =>
    (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
    ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
  let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hP_ev_eq : P_ev = E.offDiag ∪ O.offDiag := by
    ext ⟨x, y⟩; simp only [P_ev, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hev⟩; rw [val_sub_mod_two (by omega) (by omega)] at hev
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;> rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
      · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
      · omega
      · omega
      · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩
    · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩) <;>
      exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
  have hdjEO : Disjoint E.offDiag O.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
    have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
  have hP_ev_32 : #P_ev = 32 := by
    rw [hP_ev_eq, Finset.card_union_of_disjoint hdjEO, Finset.offDiag_card, Finset.offDiag_card, hE2, hO6]
  let U_ev := P_ev ∩ U_ord
  let U_od := P_od ∩ U_ord
  have hU_split : #U_ev + #U_od = #U_ord := by
    have hu : U_ev ∪ U_od = U_ord := by
      ext p; simp only [U_ev, U_od, P_ev, P_od, U_ord, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases Nat.mod_two_eq_zero_or_one (p.1 - p.2).val with h0 | h1; exact Or.inl ⟨⟨h.1, h0⟩, h⟩; exact Or.inr ⟨⟨h.1, h1⟩, h⟩
    have hd : Disjoint U_ev U_od := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hUod_ev : Even #U_od := by
    apply even_card_of_swap_inv
    intro p hp; rcases Finset.mem_inter.1 hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.1 hp1 with ⟨hpo, hod⟩; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine ⟨Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩⟩, fun h => hne (congrArg Prod.fst h).symm⟩
    · dsimp [Prod.swap]; rw [val_sub_mod_two (by omega) (by omega)] at hod ⊢; omega
    · rintro ⟨u, hu, v, hv', huv⟩; dsimp [Prod.swap] at huv
      exact (Finset.mem_filter.1 hp2).2 ⟨v, hv', u, hu, by linear_combination -huv⟩
  have hinj_diff : Set.InjOn (fun p : ZMod 246 × ZMod 246 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq; exact Prod.ext h.1 h.2
  let S : Finset (ZMod 123) := P_ev.image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123)
  have hS_inj : Set.InjOn (fun p : ZMod 246 × ZMod 246 => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123)) (P_ev : Set _) := by
    intro p hp q hq heq
    have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp); have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    exact hinj_diff hp'.1 hq'.1 (halve_even_inj (M := 123) (by omega) hp'.2 hq'.2 heq)
  have hS_card : #S = 32 := by rw [Finset.card_image_of_injOn hS_inj, hP_ev_32]
  have hS_nz : ∀ x ∈ S, x ≠ 0 := fun x hx hx0 => by
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    exact (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).2.2
      (sub_eq_zero.1 (halve_even_inj (M := 123) (by omega) (Finset.mem_filter.1 hp).2 (by simp) (by simpa using hx0)))
  have hS_neg : ∀ x ∈ S, -x ∈ S := fun x hx => by
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    have h1 := Finset.mem_filter.1 hp; rcases Finset.mem_offDiag.1 h1.1 with ⟨p1, p2, hne⟩
    have hm' : (p.2 - p.1).val % 2 = 0 := by rw [val_sub_mod_two (by omega) (by omega)]; rw [val_sub_mod_two (by omega) (by omega)] at h1; omega
    have hmem : (((p.2 - p.1).val / 2 : ℕ) : ZMod 123) ∈ S :=
      Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, hm'⟩, rfl⟩
    rw [show p.2 - p.1 = -(p.1 - p.2) by ring, halve_even_neg (M := 123) (by omega) h1.2] at hmem; exact hmem
  have hS_exits_eq : #(S.filter fun x => 2 * x ∉ S) = #U_ev := by
    have heq : (S.filter fun x => 2 * x ∉ S) = U_ev.image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123) := by
      ext x; simp only [S, U_ev, U_ord, Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h2not⟩
        refine ⟨p, ⟨hp, (Finset.mem_filter.1 hp).1, ?_⟩, rfl⟩
        rintro ⟨u, hu, v, hv', huv⟩
        have huv_ne : u ≠ v := fun h => by
          subst h; rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1 with ⟨p1, p2, hne⟩
          exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
        apply h2not; rw [← halve_even_mul2 (M := 123) (by omega) (Finset.mem_filter.1 hp).2, huv]
        exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩, by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, rfl⟩
      · rintro ⟨p, ⟨hp, _, hnotL⟩, rfl⟩
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        rintro ⟨q, hq, hqeq⟩
        rw [← halve_even_mul2 (M := 123) (by omega) (Finset.mem_filter.1 hp).2] at hqeq
        have hd := halve_even_inj (M := 123) (by omega) (Finset.mem_filter.1 hq).2 (val_two_mul_mod_two (by omega) (by omega) _) hqeq
        rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1 with ⟨q1, q2, _⟩
        exact hnotL ⟨q.1, q1, q.2, q2, hd.symm⟩
    rw [heq, Finset.card_image_of_injOn (hS_inj.mono Finset.inter_subset_left)]
  have hS_no2_of_dead0 : #Dead_ord = 0 → ∀ x ∈ S, 2 * x ∈ S → 2 * (2 * x) ∈ S := by
    intro hD0 x hx h2x
    by_contra h4not
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 h2x with ⟨q, hq, hqeq⟩
    have h2pq : 2 * (p.1 - p.2) = q.1 - q.2 := by
      rw [← halve_even_mul2 (M := 123) (by omega) (Finset.mem_filter.1 hp).2] at hqeq
      exact halve_even_inj (M := 123) (by omega) (val_two_mul_mod_two (by omega) (by omega) _) (Finset.mem_filter.1 hq).2 hqeq.symm
    have hqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (q.1 - q.2) = u - v := by
      rintro ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1 with ⟨q1, q2, hne⟩
        exact hne (mul_two_eq_of_inj hinj q1 q2 (by linear_combination huv))
      apply h4not; rw [← hqeq, ← halve_even_mul2 (M := 123) (by omega) (Finset.mem_filter.1 hq).2, huv]
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩,
        by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, rfl⟩
    have hpos : 0 < #Dead_ord := Finset.card_pos.2 ⟨p, mem_dead_of_mul2_mem_U
      (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hqU h2pq⟩
    omega
  have hdec := orb_decomp_123 S hS_nz hS_neg
  dsimp only at hdec
  let n41 : ℕ := if (41 : ZMod 123) ∈ S then 1 else 0
  let c3 : ZMod 10 → Bool := fun i => decide (3 * (2 : ZMod 123) ^ i.val ∈ S)
  let c9 : ZMod 10 → Bool := fun i => decide (9 * (2 : ZMod 123) ^ i.val ∈ S)
  let c1 : ZMod 20 → Bool := fun i => decide ((2 : ZMod 123) ^ i.val ∈ S)
  let c7 : ZMod 20 → Bool := fun i => decide (7 * (2 : ZMod 123) ^ i.val ∈ S)
  let T3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true
  let T9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true
  let T1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true
  let T7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true
  let Ex3 := Finset.univ.filter fun i : ZMod 10 => c3 i = true ∧ c3 (i + 1) = false
  let Ex9 := Finset.univ.filter fun i : ZMod 10 => c9 i = true ∧ c9 (i + 1) = false
  let Ex1 := Finset.univ.filter fun i : ZMod 20 => c1 i = true ∧ c1 (i + 1) = false
  let Ex7 := Finset.univ.filter fun i : ZMod 20 => c7 i = true ∧ c7 (i + 1) = false
  have hS_sum : 32 = 2 * n41 + 2 * #T3 + 2 * #T9 + 2 * #T1 + 2 * #T7 := hS_card ▸ hdec.1
  have hUev_2 : #U_ev = 2 * (#Ex3 + #Ex9 + #Ex1 + #Ex7) := hS_exits_eq ▸ hdec.2.2
  have hn41_le : n41 ≤ 1 := by simp only [n41]; split_ifs <;> omega
  have hT3_le : #T3 ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT9_le : #T9 ≤ 10 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT1_le : #T1 ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hT7_le : #T7 ≤ 20 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hkill_O6 : ∀ (u : ZMod 123), Function.Injective (fun x : ZMod 123 => u * x) →
      ∀ (L : List Nat), L.Pairwise (· < ·) → checkNoSidon 123 L 6 = true →
      (∀ d ∈ S, (u * d).val ∈ L) → False := fun u hu L hLs hchk hmem =>
    no_sidon_zmod123 hv hinj O (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.1 hx).2)
      6 (by omega) hO6 u hu L hLs hchk fun x hx y hy hne => hmem _
        (Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
          ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hy).1, hne⟩,
          by dsimp only; rw [val_sub_mod_two (by omega) (by omega)]; have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega⟩, rfl⟩)
  have hS3_ge6 : 6 ≤ 2 * #T3 + 2 * #T9 := by
    let O0 := O.filter fun a => a.val % 3 = 0
    let O1 := O.filter fun a => a.val % 3 = 1
    let O2 := O.filter fun a => a.val % 3 = 2
    have hOsum : #O0 + #O1 + #O2 = 6 := by
      have h1 : ∀ a ∈ O, ((if a.val % 3 = 0 then (1 : ℕ) else 0) + (if a.val % 3 = 1 then 1 else 0) +
          (if a.val % 3 = 2 then 1 else 0)) = 1 := fun a _ => by have := Nat.mod_lt a.val (by omega : 0 < 3); split_ifs <;> omega
      have h2 := Finset.sum_congr rfl h1
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h2
      rw [hO6] at h2; exact h2
    have hsub : (O0.offDiag ∪ O1.offDiag) ∪ O2.offDiag ⊆ P_ev.filter fun p => (p.1 - p.2).val % 3 = 0 := by
      intro p hp
      have hmem : p.1 ∈ O ∧ p.2 ∈ O ∧ p.1 ≠ p.2 ∧ p.1.val % 3 = p.2.val % 3 := by
        rcases Finset.mem_union.1 hp with h | h
        · rcases Finset.mem_union.1 h with h' | h' <;> rcases Finset.mem_offDiag.1 h' with ⟨h1, h2, hne⟩
          exact ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne, by rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]⟩
          exact ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne, by rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]⟩
        · rcases Finset.mem_offDiag.1 h with ⟨h1, h2, hne⟩
          exact ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1, hne, by rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 hmem.1).1, (Finset.mem_filter.1 hmem.2.1).1, hmem.2.2.1⟩,
        by rw [val_sub_mod_two (by omega) (by omega)]; have := (Finset.mem_filter.1 hmem.1).2; have := (Finset.mem_filter.1 hmem.2.1).2; omega⟩,
        by have := mod3_sub_246 p.1 p.2; omega⟩
    have hd01 : Disjoint O0.offDiag O1.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    have hd012 : Disjoint (O0.offDiag ∪ O1.offDiag) O2.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      rcases Finset.mem_union.1 h1 with h | h <;> have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h).1).2 <;> omega
    have hPev3_eq : #(P_ev.filter fun p => (p.1 - p.2).val % 3 = 0) = #(S.filter fun x => x.val % 3 = 0) := by
      have heq : (S.filter fun x => x.val % 3 = 0) =
          (P_ev.filter fun p => (p.1 - p.2).val % 3 = 0).image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123) := by
        ext x; simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hm3⟩; exact ⟨p, ⟨hp, (halve_m3_246 _ (Finset.mem_filter.1 hp).2).1 hm3⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hm3⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (halve_m3_246 _ (Finset.mem_filter.1 hp).2).2 hm3⟩
      rw [heq, Finset.card_image_of_injOn (hS_inj.mono (Finset.filter_subset _ _))]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.offDiag_card, Finset.offDiag_card, Finset.offDiag_card, hPev3_eq, hdec.2.1] at hc
    have hmul : ∀ n : ℕ, n * n - n = n * (n - 1) := fun n => by cases n <;> simp [Nat.mul_succ]
    rw [hmul #O0, hmul #O1, hmul #O2] at hc
    have hge := mod3_ge6_of_sum6 hOsum
    change _ ≤ 2 * #T3 + 2 * #T9 at hc; omega
  have hEx_tot : #Ex3 + #Ex9 + #Ex1 + #Ex7 ≤ 3 := by change 4 * #U_ord + #Dead_ord ≤ 24 at hM'; omega
  rcases (show #Ex3 + #Ex9 + #Ex1 + #Ex7 = 0 ∨ #Ex3 + #Ex9 + #Ex1 + #Ex7 = 1 ∨
      #Ex3 + #Ex9 + #Ex1 + #Ex7 = 2 ∨ #Ex3 + #Ex9 + #Ex1 + #Ex7 = 3 by omega) with hEx0 | hEx1 | hEx2 | hEx3
  · have h3 := card_of_zero_exits c3 (by change #Ex3 = 0; omega)
    have h9 := card_of_zero_exits c9 (by change #Ex9 = 0; omega)
    have h1 := card_of_zero_exits c1 (by change #Ex1 = 0; omega)
    have h7 := card_of_zero_exits c7 (by change #Ex7 = 0; omega)
    change #T3 = 0 ∨ #T3 = 10 at h3; change #T9 = 0 ∨ #T9 = 10 at h9
    change #T1 = 0 ∨ #T1 = 20 at h1; change #T7 = 0 ∨ #T7 = 20 at h7; omega
  · have hcases : (#Ex3 = 1 ∧ #Ex9 = 0 ∧ #Ex1 = 0 ∧ #Ex7 = 0) ∨
                  (#Ex3 = 0 ∧ #Ex9 = 1 ∧ #Ex1 = 0 ∧ #Ex7 = 0) ∨
                  (#Ex3 = 0 ∧ #Ex9 = 0 ∧ #Ex1 = 1 ∧ #Ex7 = 0) ∨
                  (#Ex3 = 0 ∧ #Ex9 = 0 ∧ #Ex1 = 0 ∧ #Ex7 = 1) := by omega
    rcases hcases with ⟨e3, e9, e1, e7⟩ | ⟨e3, e9, e1, e7⟩ | ⟨e3, e9, e1, e7⟩ | ⟨e3, e9, e1, e7⟩
    · have h9 := card_of_zero_exits c9 e9; have h1 := card_of_zero_exits c1 e1; have h7 := card_of_zero_exits c7 e7
      change #T9 = 0 ∨ #T9 = 10 at h9; change #T1 = 0 ∨ #T1 = 20 at h1; change #T7 = 0 ∨ #T7 = 20 at h7
      have hbd : 0 < #T3 ∧ #T3 ≤ 6 ∧ #T1 = 0 ∧ #T7 = 0 := by omega
      obtain ⟨r0, hr0⟩ := arc_of_period c3 hbd.1 (by change #T3 < 10; omega) (by change #Ex3 ≤ 1; omega)
      refine kill_O3O9_arc_246 hS_nz hS_neg hkill_O6
        (fun i hi => by have : 0 < #T1 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
        (fun i hi => by have : 0 < #T7 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
        (Or.inl ⟨r0, fun i hi => by rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T3 at hm; exact ⟨m, by omega, rfl⟩⟩)
    · have h3 := card_of_zero_exits c3 e3; have h1 := card_of_zero_exits c1 e1; have h7 := card_of_zero_exits c7 e7
      change #T3 = 0 ∨ #T3 = 10 at h3; change #T1 = 0 ∨ #T1 = 20 at h1; change #T7 = 0 ∨ #T7 = 20 at h7
      have hbd : 0 < #T9 ∧ #T9 ≤ 6 ∧ #T1 = 0 ∧ #T7 = 0 := by omega
      obtain ⟨r0, hr0⟩ := arc_of_period c9 hbd.1 (by change #T9 < 10; omega) (by change #Ex9 ≤ 1; omega)
      refine kill_O3O9_arc_246 hS_nz hS_neg hkill_O6
        (fun i hi => by have : 0 < #T1 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
        (fun i hi => by have : 0 < #T7 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
        (Or.inr ⟨r0, fun i hi => by rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T9 at hm; exact ⟨m, by omega, rfl⟩⟩)
    · have h3 := card_of_zero_exits c3 e3; have h9 := card_of_zero_exits c9 e9; have h7 := card_of_zero_exits c7 e7
      change #T3 = 0 ∨ #T3 = 10 at h3; change #T9 = 0 ∨ #T9 = 10 at h9; change #T7 = 0 ∨ #T7 = 20 at h7
      have hbd : 0 < #T1 ∧ #T1 ≤ 12 ∧ #T7 = 0 ∧ (#T9 = 0 ∨ #T3 = 0) := by omega
      obtain ⟨r0, hr0⟩ := arc_of_period c1 hbd.1 (by change #T1 < 20; omega) (by change #Ex1 ≤ 1; omega)
      refine kill_P1P7_arc_246 hS_nz hS_neg hkill_O6
        (hbd.2.2.2.elim
          (fun h90 => Or.inl fun i hi => by have : 0 < #T9 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
          (fun h30 => Or.inr fun i hi => by have : 0 < #T3 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega))
        (Or.inl ⟨r0, fun i hi => by rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T1 at hm; exact ⟨m, by omega, rfl⟩,
          fun i hi => by have : 0 < #T7 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega⟩)
    · have h3 := card_of_zero_exits c3 e3; have h9 := card_of_zero_exits c9 e9; have h1 := card_of_zero_exits c1 e1
      change #T3 = 0 ∨ #T3 = 10 at h3; change #T9 = 0 ∨ #T9 = 10 at h9; change #T1 = 0 ∨ #T1 = 20 at h1
      have hbd : 0 < #T7 ∧ #T7 ≤ 12 ∧ #T1 = 0 ∧ (#T9 = 0 ∨ #T3 = 0) := by omega
      obtain ⟨r0, hr0⟩ := arc_of_period c7 hbd.1 (by change #T7 < 20; omega) (by change #Ex7 ≤ 1; omega)
      refine kill_P1P7_arc_246 hS_nz hS_neg hkill_O6
        (hbd.2.2.2.elim
          (fun h90 => Or.inl fun i hi => by have : 0 < #T9 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega)
          (fun h30 => Or.inr fun i hi => by have : 0 < #T3 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega))
        (Or.inr ⟨r0, fun i hi => by rcases (hr0 i).1 (decide_eq_true hi) with ⟨m, hm, rfl⟩; change m < #T7 at hm; exact ⟨m, by omega, rfl⟩,
          fun i hi => by have : 0 < #T1 := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true hi⟩⟩; omega⟩)
  · have hUod0 : #U_od = 0 := by
      rcases hUod_ev with ⟨ku, hku⟩
      by_contra hne
      have hD0 : #Dead_ord = 0 := by change 4 * #U_ord + #Dead_ord ≤ 24 at hM'; omega
      have hnd := no_dead_card_le_exits_123 S hS_neg (hS_no2_of_dead0 hD0)
      dsimp only at hnd
      rcases hnd.1 with h3 | h3 <;> rcases hnd.2.1 with h9 | h9 <;> rcases hnd.2.2.1 with h1 | h1 <;> rcases hnd.2.2.2 with h7 | h7
      all_goals (first | change #T3 = _ at h3 | change #T3 ≤ #Ex3 at h3)
      all_goals (first | change #T9 = _ at h9 | change #T9 ≤ #Ex9 at h9)
      all_goals (first | change #T1 = _ at h1 | change #T1 ≤ #Ex1 at h1)
      all_goals (first | change #T7 = _ at h7 | change #T7 ≤ #Ex7 at h7)
      all_goals omega
    exact no_valid_246_e2_o6_ex2 hv hinj hA hE2 hO6 hUod0 S rfl hS_card hS_nz hS_neg (by omega) hkill_O6
  · have hD0 : #Dead_ord = 0 := by change 4 * #U_ord + #Dead_ord ≤ 24 at hM'; omega
    have hnd := no_dead_card_le_exits_123 S hS_neg (hS_no2_of_dead0 hD0)
    dsimp only at hnd
    rcases hnd.1 with h3 | h3 <;> rcases hnd.2.1 with h9 | h9 <;> rcases hnd.2.2.1 with h1 | h1 <;> rcases hnd.2.2.2 with h7 | h7
    all_goals (first | change #T3 = _ at h3 | change #T3 ≤ #Ex3 at h3)
    all_goals (first | change #T9 = _ at h9 | change #T9 ≤ #Ex9 at h9)
    all_goals (first | change #T1 = _ at h1 | change #T1 ≤ #Ex1 at h1)
    all_goals (first | change #T7 = _ at h7 | change #T7 ≤ #Ex7 at h7)
    all_goals omega

private lemma no_valid_246_e3_o5 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 246)))
    (hA : #A = 8)
    (hE_3 : #(A.filter fun a => a.val % 2 = 0) = 3)
    (hO_5 : #(A.filter fun a => a.val % 2 = 1) = 5)
    (hM' : 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤ 24) : False := by
  classical
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Dead_ord := A.offDiag.filter fun p =>
    (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
    ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
  let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
  have hP_ev_26 : #P_ev = 26 := by
    have hu : P_ev = E.offDiag ∪ O.offDiag := by
      ext ⟨x, y⟩; simp only [P_ev, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
      constructor
      · rintro ⟨⟨hx, hy, hne⟩, hev⟩; rw [val_sub_mod_two (by omega) (by omega)] at hev
        rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;> rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
        · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
        · omega
        · omega
        · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩
      · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩) <;>
        exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
    have hd : Disjoint E.offDiag O.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
    rw [hu, Finset.card_union_of_disjoint hd, Finset.offDiag_card, Finset.offDiag_card, hE_3, hO_5]
  have hP_od_30 : #P_od = 30 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) (fun p => (p.1 - p.2).val % 2 = 0)
    have h2 : A.offDiag.filter (fun p => ¬ (p.1 - p.2).val % 2 = 0) = P_od := by
      ext p; simp only [P_od, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    change #P_ev + #(A.offDiag.filter fun p => ¬ (p.1 - p.2).val % 2 = 0) = #A.offDiag at h1
    rw [h2, Finset.offDiag_card, hA, hP_ev_26] at h1; omega
  let U_ev := P_ev ∩ U_ord
  let U_od := P_od ∩ U_ord
  let L_od := P_od \ U_od
  have hU_split : #U_ev + #U_od = #U_ord := by
    have hu : U_ev ∪ U_od = U_ord := by
      ext p; simp only [U_ev, U_od, P_ev, P_od, U_ord, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases Nat.mod_two_eq_zero_or_one (p.1 - p.2).val with h0 | h1; exact Or.inl ⟨⟨h.1, h0⟩, h⟩; exact Or.inr ⟨⟨h.1, h1⟩, h⟩
    have hd : Disjoint U_ev U_od := Finset.disjoint_left.2 fun p h1 h2 => by
      have a := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hinj_diff : Set.InjOn (fun p : ZMod 246 × ZMod 246 => p.1 - p.2) (A.offDiag : Set _) := by
    intro p hp q hq heq
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
    rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
    have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq; exact Prod.ext h.1 h.2
  have hLod_maps : (L_od.image fun p => 2 * (p.1 - p.2)) ⊆ P_ev.image fun p => p.1 - p.2 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_sdiff.1 hp with ⟨hpod, hnotU⟩
    have hpo := (Finset.mem_filter.1 hpod).1
    have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
      by_contra hnot; exact hnotU (Finset.mem_inter.2 ⟨hpod, Finset.mem_filter.2 ⟨hpo, hnot⟩⟩)
    rcases hL with ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
      exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩,
      by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, huv.symm⟩
  have hLod_inj : Set.InjOn (fun p : ZMod 246 × ZMod 246 => 2 * (p.1 - p.2)) (L_od : Set _) := by
    intro p hp q hq heq
    have hp' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
    have hq' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)).1
    exact hinj_diff (Finset.mem_filter.1 hp').1 (Finset.mem_filter.1 hq').1
      (mul2_inj_same_parity_oddM (M := 123) (by omega) (by omega) (by rw [(Finset.mem_filter.1 hp').2, (Finset.mem_filter.1 hq').2]) heq)
  have hLod_le : #L_od ≤ 26 := by
    have hc := Finset.card_le_card hLod_maps
    rw [Finset.card_image_of_injOn hLod_inj, Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _)), hP_ev_26] at hc
    exact hc
  have hUod_ge4 : 4 ≤ #U_od := by
    have hs := Finset.card_sdiff_add_card_inter P_od U_od
    rw [Finset.inter_eq_right.2 Finset.inter_subset_left] at hs
    change #L_od + #U_od = #P_od at hs; omega
  have hUev_ev : Even #U_ev := by
    apply even_card_of_swap_inv
    intro p hp; rcases Finset.mem_inter.1 hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.1 hp1 with ⟨hpo, hev⟩; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine ⟨Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, ?_⟩⟩, fun h => hne (congrArg Prod.fst h).symm⟩
    · dsimp [Prod.swap]; rw [val_sub_mod_two (by omega) (by omega)] at hev ⊢; omega
    · rintro ⟨u, hu, v, hv', huv⟩; dsimp [Prod.swap] at huv
      exact (Finset.mem_filter.1 hp2).2 ⟨v, hv', u, hu, by linear_combination -huv⟩
  have hUev_02 : #U_ev = 0 ∨ (#U_ev = 2 ∧ #U_od = 4 ∧ #Dead_ord = 0) := by
    rcases hUev_ev with ⟨k, hk⟩; change 4 * #U_ord + #Dead_ord ≤ 24 at hM'; omega
  rcases hUev_02 with hUev0 | ⟨hUev2, hUod4, hD0⟩
  · let S : Finset (ZMod 123) := P_ev.image fun p => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123)
    have hS_inj : Set.InjOn (fun p : ZMod 246 × ZMod 246 => (((p.1 - p.2).val / 2 : ℕ) : ZMod 123)) (P_ev : Set _) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp); have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      exact hinj_diff hp'.1 hq'.1 (halve_even_inj (M := 123) (by omega) hp'.2 hq'.2 heq)
    have hS_26 : #S = 26 := by rw [Finset.card_image_of_injOn hS_inj, hP_ev_26]
    have hS_nz : ∀ x ∈ S, x ≠ 0 := fun x hx hx0 => by
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).2.2
        (sub_eq_zero.1 (halve_even_inj (M := 123) (by omega) (Finset.mem_filter.1 hp).2 (by simp) (by simpa using hx0)))
    have hS_neg : ∀ x ∈ S, -x ∈ S := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      have h1 := Finset.mem_filter.1 hp; rcases Finset.mem_offDiag.1 h1.1 with ⟨p1, p2, hne⟩
      have hm' : (p.2 - p.1).val % 2 = 0 := by rw [val_sub_mod_two (by omega) (by omega)]; rw [val_sub_mod_two (by omega) (by omega)] at h1; omega
      have hmem : (((p.2 - p.1).val / 2 : ℕ) : ZMod 123) ∈ S :=
        Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, hm'⟩, rfl⟩
      rw [show p.2 - p.1 = -(p.1 - p.2) by ring, halve_even_neg (M := 123) (by omega) h1.2] at hmem; exact hmem
    have hS_mul2 : ∀ x ∈ S, 2 * x ∈ S := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      have h1 := Finset.mem_filter.1 hp
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot; have : 0 < #U_ev := Finset.card_pos.2 ⟨p, Finset.mem_inter.2 ⟨hp, Finset.mem_filter.2 ⟨h1.1, hnot⟩⟩⟩; omega
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 h1.1 with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      rw [← halve_even_mul2 (M := 123) (by omega) h1.2, huv]
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩,
        by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, rfl⟩
    have hpow : ∀ x ∈ S, ∀ k : ℕ, (2 : ZMod 123) ^ k * x ∈ S := fun x hx k => by
      induction k with | zero => simpa using hx | succ k ih => rw [pow_succ', mul_assoc]; exact hS_mul2 _ ih
    have htag_c : ∀ t ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        #(S.filter fun x => orbTag123 x = t) = 0 ∨
        #(S.filter fun x => orbTag123 x = t) = (if t = 1 then 2 else if t = 2 ∨ t = 3 then 20 else 40) := by
      intro t _
      rcases (S.filter fun x => orbTag123 x = t).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
      · left; rw [hemp]; simp
      · right
        have hxS := (Finset.mem_filter.1 hx).1; have hxt := (Finset.mem_filter.1 hx).2
        have heq : (S.filter fun y => orbTag123 y = t) =
            ((Finset.range 20).image (fun k => (2 : ZMod 123) ^ k * x) ∪
             (Finset.range 20).image (fun k => -((2 : ZMod 123) ^ k * x))) := by
          apply Finset.Subset.antisymm
          · intro y hy; rw [zmod123_orb_eq_tag x (hS_nz x hxS)]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.trans hxt.symm⟩
          · intro y hy
            have hyS : y ∈ S := by
              rcases Finset.mem_union.1 hy with h | h <;> rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩
              exact hpow x hxS k; exact hS_neg _ (hpow x hxS k)
            rw [zmod123_orb_eq_tag x (hS_nz x hxS)] at hy
            exact Finset.mem_filter.2 ⟨hyS, (Finset.mem_filter.1 hy).2.trans hxt⟩
        rw [heq, zmod123_orb_sz x (hS_nz x hxS), hxt]
    have hsum : #(S.filter fun x => orbTag123 x = 1) + #(S.filter fun x => orbTag123 x = 2) +
        #(S.filter fun x => orbTag123 x = 3) + #(S.filter fun x => orbTag123 x = 4) +
        #(S.filter fun x => orbTag123 x = 5) = 26 := by
      have h1 : ∀ x ∈ S,
          ((if orbTag123 x = 1 then (1 : ℕ) else 0) + (if orbTag123 x = 2 then 1 else 0) +
           (if orbTag123 x = 3 then 1 else 0) + (if orbTag123 x = 4 then 1 else 0) +
           (if orbTag123 x = 5 then 1 else 0)) = 1 := fun x hx => by
        rcases zmod123_tag_range x (hS_nz x hx) with h | h | h | h | h <;> simp [h]
      have h2 := Finset.sum_congr rfl h1
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter] at h2
      rw [hS_26] at h2; exact h2
    have c1 := htag_c 1 (by decide); have c2 := htag_c 2 (by decide); have c3 := htag_c 3 (by decide)
    have c4 := htag_c 4 (by decide); have c5 := htag_c 5 (by decide)
    simp only [reduceCtorEq, or_self, ↓reduceIte, or_true, true_or, Nat.reduceEqDiff] at c1 c2 c3 c4 c5
    omega
  · have hLod26 : #L_od = 26 := by
      have hs := Finset.card_sdiff_add_card_inter P_od U_od
      rw [Finset.inter_eq_right.2 Finset.inter_subset_left] at hs
      change #L_od + #U_od = #P_od at hs; omega
    have himg_eq : (L_od.image fun p => 2 * (p.1 - p.2)) = P_ev.image fun p => p.1 - p.2 :=
      Finset.eq_of_subset_of_card_le hLod_maps (by
        rw [Finset.card_image_of_injOn hLod_inj, Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _)), hLod26, hP_ev_26])
    obtain ⟨q, hqUev⟩ := Finset.card_pos.1 (by omega : 0 < #U_ev)
    have hq_mem : q.1 - q.2 ∈ L_od.image fun p => 2 * (p.1 - p.2) := by
      rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_inter.1 hqUev).1
    rcases Finset.mem_image.1 hq_mem with ⟨p, hpLod, hpq⟩
    have hqU := (Finset.mem_inter.1 hqUev).2
    have hpos : 0 < #Dead_ord := Finset.card_pos.2 ⟨p, mem_dead_of_mul2_mem_U
      (Finset.mem_filter.1 (Finset.mem_sdiff.1 hpLod).1).1 (Finset.mem_filter.1 hqU).1 (Finset.mem_filter.1 hqU).2 hpq⟩
    omega

private lemma no_valid_246 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 246)))
    (hA : #A = 8)
    (hE2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (hEO : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)) : False := by
  classical
  have hQ4 : #(A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) = 0 :=
    card_Q4_eq_zero_of_mod4_two (by omega) (by omega) hinj
  have hM := master_ineq_card8 (by omega) hv hinj hA
  rw [hQ4] at hM
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let Dead_ord := A.offDiag.filter fun p =>
    (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
    ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  have hM' : 4 * #U_ord + #Dead_ord ≤ 24 := by
    change 714 + 4 * #U_ord + #Dead_ord ≤ 3 * 246 + 3 * 0 at hM; omega
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hsumEO : #E + #O = 8 := by rw [parity_card_sum, hA]
  have hE_cases : #E = 2 ∨ #E = 3 ∨ #E = 4 := by change 2 ≤ #E at hE2; change #E ≤ #O at hEO; omega
  rcases hE_cases with hE_2 | hE_3 | hE_4
  · exact no_valid_246_e2_o6 hv hinj hA hE_2 (by change #O = 6; omega) hM'
  · exact no_valid_246_e3_o5 hv hinj hA hE_3 (by change #O = 5; omega) hM'
  · have hO_4 : #O = 4 := by omega
    let P_ev := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 0
    let P_od := A.offDiag.filter fun p => (p.1 - p.2).val % 2 = 1
    have hP_ev_24 : #P_ev = 24 := by
      have hu : P_ev = E.offDiag ∪ O.offDiag := by
        ext ⟨x, y⟩; simp only [P_ev, E, O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
        constructor
        · rintro ⟨⟨hx, hy, hne⟩, hev⟩; rw [val_sub_mod_two (by omega) (by omega)] at hev
          rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;> rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
          · left; exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
          · omega
          · omega
          · right; exact ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩
        · rintro (⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx1⟩, ⟨hy, hy1⟩, hne⟩) <;>
          exact ⟨⟨hx, hy, hne⟩, by rw [val_sub_mod_two (by omega) (by omega)]; omega⟩
      have hd : Disjoint E.offDiag O.offDiag := Finset.disjoint_left.2 fun p h1 h2 => by
        have a := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2; have b := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2; omega
      rw [hu, Finset.card_union_of_disjoint hd, Finset.offDiag_card, Finset.offDiag_card, hE_4, hO_4]
    have hP_od_32 : #P_od = 32 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) (fun p => (p.1 - p.2).val % 2 = 0)
      have h2 : A.offDiag.filter (fun p => ¬ (p.1 - p.2).val % 2 = 0) = P_od := by
        ext p; simp only [P_od, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      change #P_ev + #(A.offDiag.filter fun p => ¬ (p.1 - p.2).val % 2 = 0) = #A.offDiag at h1
      rw [h2, Finset.offDiag_card, hA, hP_ev_24] at h1; omega
    let L_od := P_od \ U_ord
    have hinj_diff : Set.InjOn (fun p : ZMod 246 × ZMod 246 => p.1 - p.2) (A.offDiag : Set _) := by
      intro p hp q hq heq
      rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hp) with ⟨p1, p2, hpne⟩
      rcases Finset.mem_offDiag.1 (Finset.mem_coe.1 hq) with ⟨q1, q2, _⟩
      have h := uniq_diff_of_inj hv hinj p1 p2 q1 q2 hpne heq; exact Prod.ext h.1 h.2
    have hLod_maps : (L_od.image fun p => 2 * (p.1 - p.2)) ⊆ P_ev.image fun p => p.1 - p.2 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_sdiff.1 hp with ⟨hpod, hnotU⟩
      have hpo := (Finset.mem_filter.1 hpod).1
      have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v := by
        by_contra hnot; exact hnotU (Finset.mem_filter.2 ⟨hpo, hnot⟩)
      rcases hL with ⟨u, hu, v, hv', huv⟩
      have huv_ne : u ≠ v := fun h => by
        subst h; rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
        exact hne (mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
      exact Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, hv', huv_ne⟩,
        by rw [← huv]; exact val_two_mul_mod_two (by omega) (by omega) _⟩, huv.symm⟩
    have hLod_inj : Set.InjOn (fun p : ZMod 246 × ZMod 246 => 2 * (p.1 - p.2)) (L_od : Set _) := by
      intro p hp q hq heq
      have hp' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
      have hq' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)).1
      exact hinj_diff (Finset.mem_filter.1 hp').1 (Finset.mem_filter.1 hq').1
        (mul2_inj_same_parity_oddM (M := 123) (by omega) (by omega) (by rw [(Finset.mem_filter.1 hp').2, (Finset.mem_filter.1 hq').2]) heq)
    have hLod_le : #L_od ≤ 24 := by
      have hc := Finset.card_le_card hLod_maps
      rw [Finset.card_image_of_injOn hLod_inj, Finset.card_image_of_injOn (hinj_diff.mono (Finset.filter_subset _ _)), hP_ev_24] at hc
      exact hc
    have hs := Finset.card_sdiff_add_card_inter P_od U_ord
    have hi : #(P_od ∩ U_ord) ≤ #U_ord := Finset.card_le_card Finset.inter_subset_right
    change #L_od + #(P_od ∩ U_ord) = #P_od at hs; omega

end Endgame246

end OMA.P_Arxiv_2607_08366_H2

open Finset in
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H2 := by
  intro N hlo hhi hev A hA hinj hE hO hv
  have hN : 0 < N := by omega
  have hM := OMA.P_Arxiv_2607_08366_H2.master_ineq_card8 hN hv hinj hA
  have hQ4_sub : (A.offDiag.filter fun p => 2 * (2 * (p.1 - p.2)) = 0) ⊆
      (A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpo, h4⟩
    rcases Finset.mem_offDiag.1 hpo with ⟨p1, p2, hne⟩
    refine Finset.mem_filter.2 ⟨hpo, ?_⟩
    rintro ⟨u, hu, v, hv', huv⟩
    have huv_ne : u ≠ v := fun h => by
      subst h; exact hne (OMA.P_Arxiv_2607_08366_H2.mul_two_eq_of_inj hinj p1 p2 (by linear_combination huv))
    exact huv_ne (OMA.P_Arxiv_2607_08366_H2.mul_two_eq_of_inj hinj hu hv' (by linear_combination h4 - 2 * huv))
  have hQ4_le_U := Finset.card_le_card hQ4_sub
  have hN_ge : 238 ≤ N := by omega
  suffices hbal : ∀ B : Finset (ZMod N), #B = 8 → Set.InjOn (fun x => 2 * x) (B : Set (ZMod N)) →
      2 ≤ #(B.filter fun a => a.val % 2 = 0) →
      #(B.filter fun a => a.val % 2 = 0) ≤ #(B.filter fun a => a.val % 2 = 1) →
      Arxiv.«2607.08366».IsValidMod B → False by
    by_cases hle : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1)
    · exact hbal A hA hinj hE hle hv
    · let B := A.image (· + 1)
      have hB : #B = 8 := by rw [Finset.card_image_of_injective _ (add_left_injective 1), hA]
      have hBinj : Set.InjOn (fun x => 2 * x) (B : Set (ZMod N)) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, hb, rfl⟩
        rw [hinj ha hb (by linear_combination hxy)]
      have hsw := OMA.P_Arxiv_2607_08366_H2.shift_one_swaps_parity hN hev A
      exact hbal B hB hBinj (by rw [hsw.1]; exact hO) (by rw [hsw.1, hsw.2]; omega)
        (OMA.P_Arxiv_2607_08366_H2.valid_translate hv 1)
  intro B hB hBinj hBE hBEO hBv
  have hN_cases : N = 238 ∨ N = 240 ∨ N = 242 ∨ N = 244 ∨ N = 246 := by omega
  rcases hN_cases with rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_Arxiv_2607_08366_H2.no_valid_238 hBv hBinj hB hBE hBEO
  · exact OMA.P_Arxiv_2607_08366_H2.no_valid_240 hBv hBinj hB hBE hBEO
  · exact OMA.P_Arxiv_2607_08366_H2.no_valid_242 hBv hBinj hB hBE hBEO
  · exact OMA.P_Arxiv_2607_08366_H2.no_valid_244 hBv hBinj hB hBE hBEO
  · exact OMA.P_Arxiv_2607_08366_H2.no_valid_246 hBv hBinj hB hBE hBEO
