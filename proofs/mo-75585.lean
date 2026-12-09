import OMAStatements.S_mo_75585
import Mathlib

-- Problem: mo-75585 (Rolled up from merged reduction `mo-75585.R2` and steps (`@Jianxiang21, @apullin`).)
-- Credit: @apullin


/-!
# Identifying ground points in the union-closed family problem

Let the generators be k-sets and let their number be the binomial coefficient
n choose k. A counterexample of minimum support must use between n+1 and nk
points. Every pair of those points either belongs to a generator or identifying
the two points merges two generators. H1 treats support n+1, H2 the larger
supports. The proof settles n=k+1 for every k, including uniqueness.

For the upper bound on support, a minimum subcover has a private point in each
member. Its subfamilies have distinct unions. For the identification argument,
the image of a union is the union of the images. If identifying two points gives
the complete family on n points, the split points yield two distinct unions
with the same image, so uniqueness survives the induction.

Credit: @Jianxiang21. The target is Peter Hegarty's MathOverflow question 75585.
-/

namespace OMA.R_mo_75585_R2

open Finset
open OMA.S_mo_75585 (gen)

private lemma mem_gen {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = A := by
  simp [gen, and_assoc]

private lemma image_support (f : ℕ → ℕ) (F : Finset (Finset ℕ)) :
    (F.image (Finset.image f)).sup id = (F.sup id).image f := by
  simp only [sup_eq_biUnion, image_biUnion, biUnion_image, id_eq]

private lemma projection_subset (f : ℕ → ℕ) (F : Finset (Finset ℕ)) :
    gen (F.image (Finset.image f)) ⊆ (gen F).image (Finset.image f) := by
  intro A hA
  obtain ⟨G,hG,hne,rfl⟩ := mem_gen.mp hA
  let L := F.filter (fun B => B.image f ∈ G)
  have him : L.image (Finset.image f) = G := by
    ext B
    constructor
    · rintro h
      obtain ⟨C,hC,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hC).2
    · intro hB
      obtain ⟨C,hC,rfl⟩ := mem_image.mp (hG hB)
      exact mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,hB⟩,rfl⟩
  have hL : L.Nonempty := by
    rw [← him] at hne
    exact image_nonempty.mp hne
  exact mem_image.mpr ⟨L.sup id, mem_gen.mpr ⟨L,filter_subset ..,hL,rfl⟩,
    (image_support f L).symm.trans (congrArg (fun s : Finset (Finset ℕ) => s.sup id) him)⟩

private lemma merged_support_card {U : Finset ℕ} {a b : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    (U.image (fun x => if x = b then a else x)).card = U.card - 1 := by
  have eq : U.image (fun x => if x = b then a else x) = U.erase b := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      by_cases h : y = b
      · simp [h, hab, ha]
      · simp [h, hy]
    · intro hx
      obtain ⟨hxb,hxU⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x,hxU,if_neg hxb⟩
  rw [eq, card_erase_of_mem hb]

private lemma no_pair_card {A : Finset ℕ} {a b : ℕ} (hab : ¬ (a ∈ A ∧ b ∈ A)) :
    (A.image (fun x => if x = b then a else x)).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  change x ∈ A at hx
  change y ∈ A at hy
  dsimp at h
  split_ifs at h <;> grind




private lemma independent_cover (F : Finset (Finset ℕ)) :
    ∃ G ⊆ F, G.sup id = F.sup id ∧
      Set.InjOn (fun T : Finset (Finset ℕ) => T.sup id) (G.powerset : Set (Finset (Finset ℕ))) := by
  let covers := F.powerset.filter (fun G => G.sup id = F.sup id)
  have hall : F ∈ covers := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), rfl⟩
  obtain ⟨G,hG,hmin⟩ := covers.exists_min_image Finset.card ⟨F,hall⟩
  obtain ⟨hGF,hs⟩ := mem_filter.mp hG
  have hsub := mem_powerset.mp hGF
  refine ⟨G,hsub,hs,?_⟩
  have private_point {A : Finset ℕ} (hA : A ∈ G) : ¬ A ⊆ (G.erase A).sup id := by
    intro hbad
    have he : (G.erase A).sup id = G.sup id := by
      apply le_antisymm (sup_mono (erase_subset ..))
      apply Finset.sup_le
      intro B hB
      by_cases hb : B = A
      · simpa [hb] using hbad
      · exact le_sup (f := id) (mem_erase.mpr ⟨hb,hB⟩)
    have herase : G.erase A ∈ covers :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hsub),he.trans hs⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hA)) (hmin _ herase)
  have recover {L Q : Finset (Finset ℕ)} (hL : L ⊆ G) (hQ : Q ⊆ G)
      (heq : L.sup id = Q.sup id) : L ⊆ Q := by
    intro A hA
    by_contra ha
    apply private_point (hL hA)
    have h1 : A ≤ L.sup id := le_sup (f := id) hA
    rw [heq] at h1
    exact h1.trans (sup_mono (fun B hB => mem_erase.mpr ⟨fun e => ha (e ▸ hB),hQ hB⟩))
  intro L hL Q hQ heq
  exact Subset.antisymm (recover (mem_powerset.mp hL) (mem_powerset.mp hQ) heq)
    (recover (mem_powerset.mp hQ) (mem_powerset.mp hL) heq.symm)

private lemma large_support {F : Finset (Finset ℕ)} {k n : ℕ}
    (hn : 0 < n) (uniform : ∀ A ∈ F, A.card = k) (large : n * k < (F.sup id).card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  obtain ⟨G,hG,hs,hinj⟩ := independent_cover F
  have bound : (F.sup id).card ≤ G.card * k := by
    rw [← hs, sup_eq_biUnion]
    exact card_biUnion_le.trans (sum_const_nat (fun A hA => uniform A (hG hA))).le
  have hsize : n < G.card := by
    by_contra! h
    exact (not_le_of_gt large) (bound.trans (Nat.mul_le_mul_right _ h))
  have maps : Set.MapsTo (fun T : Finset (Finset ℕ) => T.sup id)
      G.powerset (↑(insert ∅ (gen F)) : Set (Finset ℕ)) := by
    intro T hT
    by_cases he : T.Nonempty
    · exact mem_insert_of_mem (mem_gen.mpr ⟨T,(mem_powerset.mp hT).trans hG,he,rfl⟩)
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hcount := card_le_card_of_injOn _ maps hinj
  rw [card_powerset] at hcount
  have hins := card_insert_le ∅ (gen F)
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) hsize
  rw [pow_succ] at hg
  have htwo : 1 < 2 ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hsum : (∑ j ∈ Icc k n, n.choose j) ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    · intros; omega
  omega


private lemma codimension_one {F : Finset (Finset ℕ)} {k : ℕ}
    (hk : 0 < k) (hF : F.card = k + 1) (uniform : ∀ A ∈ F, A.card = k)
    (hU : k + 1 < (F.sup id).card) :
    k + 2 < (gen F).card := by
  let U := F.sup id
  have inside {A : Finset ℕ} (hA : A ∈ F) : A ⊆ U := le_sup (f := id) hA
  have pair : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∪ B ≠ U := by
    by_contra! hall
    have hd : (F : Set (Finset ℕ)).PairwiseDisjoint (fun A => U \ A) := by
      intro A hA B hB hab
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxU,hxa⟩ := mem_sdiff.mp hx
      rw [← hall A hA B hB hab] at hxU
      exact (mem_union.mp hxU).elim hxa (mem_sdiff.mp hy).2
    have hsub : F.biUnion (fun A => U \ A) ⊆ U := by
      intro x hx
      obtain ⟨A,_,ha⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp ha).1
    have count := card_le_card hsub
    rw [card_biUnion hd, sum_const_nat (m := U.card - k) (fun A ha => by
      rw [card_sdiff_of_subset (inside ha), uniform A ha]), hF] at count
    change k + 1 < U.card at hU
    have hdiff : U.card = k + (U.card - k) := by omega
    have hprod := Nat.mul_le_mul_left k (show 2 ≤ U.card - k by omega)
    nlinarith only [count, hdiff, hprod, hk]
  obtain ⟨A,hA,B,hB,hab,hpair⟩ := pair
  have big : k < (A ∪ B).card := by
    by_contra! h
    have ea := eq_of_subset_of_card_le (subset_union_left (s₂ := B)) (h.trans_eq (uniform A hA).symm)
    have eb := eq_of_subset_of_card_le (subset_union_right (s₁ := A)) (h.trans_eq (uniform B hB).symm)
    exact hab (ea.trans eb.symm)
  have hUF : U ∉ F := by
    intro h
    change k + 1 < U.card at hU
    have := uniform U h
    omega
  have hpairF : A ∪ B ∉ F := by
    intro h
    exact (uniform _ h).not_gt big
  have huGen : U ∈ gen F := mem_gen.mpr ⟨F,Subset.rfl,⟨A,hA⟩,rfl⟩
  have hpGen : A ∪ B ∈ gen F := by
    apply mem_gen.mpr
    refine ⟨{A,B},by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hA hB,by simp,?_⟩
    simp
  have hFG : F ⊆ gen F := by
    intro X hX
    exact mem_gen.mpr ⟨{X},by simpa,by simp,by simp⟩
  have hs : insert U (insert (A ∪ B) F) ⊆ gen F := by
    simpa only [insert_subset_iff] using And.intro huGen (And.intro hpGen hFG)
  have hc := card_le_card hs
  rw [card_insert_of_notMem (by simp [hpair.symm, hUF] : U ∉ insert (A ∪ B) F),
    card_insert_of_notMem hpairF, hF] at hc
  omega


private lemma clique_card {k : ℕ} (hk : 0 < k) (T : Finset ℕ) :
    (gen (T.powersetCard k)).card = ∑ j ∈ Icc k T.card, T.card.choose j := by
  let D := T.powerset.filter (fun U => k ≤ U.card)
  have eq : gen (T.powersetCard k) = D := by
    ext U
    constructor
    · intro h
      obtain ⟨G,hG,⟨A,hA⟩,rfl⟩ := mem_gen.mp h
      have hT : G.sup id ⊆ T :=
        Finset.sup_le fun B hB => (mem_powersetCard.mp (hG hB)).1
      exact mem_filter.mpr ⟨mem_powerset.mpr hT,
        (mem_powersetCard.mp (hG hA)).2 ▸ card_le_card (le_sup (f := id) hA)⟩
    · intro h
      obtain ⟨hUT,hkU⟩ := mem_filter.mp h
      have hsub := mem_powerset.mp hUT
      obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hkU
      apply mem_gen.mpr
      refine ⟨U.powersetCard k, fun B hb => mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hb).1.trans hsub,(mem_powersetCard.mp hb).2⟩,
        ⟨A, mem_powersetCard.mpr ⟨hA,ha⟩⟩,?_⟩
      apply Subset.antisymm (Finset.sup_le fun B hB => (mem_powersetCard.mp hB).1)
      intro x hx
      obtain ⟨B,hxB,hBU,hcard⟩ := exists_subsuperset_card_eq
        (singleton_subset_iff.mpr hx) (by simpa using (show 1 ≤ k by omega)) hkU
      exact Finset.mem_sup.mpr ⟨B,mem_powersetCard.mpr ⟨hBU,hcard⟩,singleton_subset_iff.mp hxB⟩
  rw [eq]
  have maps : Set.MapsTo Finset.card (D : Set (Finset ℕ)) (↑(Icc k T.card) : Set ℕ) := by
    intro A hA
    obtain ⟨ha,hkA⟩ := mem_filter.mp hA
    exact mem_Icc.mpr ⟨hkA,card_le_card (mem_powerset.mp ha)⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro j hj
  have fiber : D.filter (fun A => A.card = j) = T.powersetCard j := by
    ext A
    simp only [D, mem_filter, mem_powerset, mem_powersetCard]
    have := (mem_Icc.mp hj).1
    grind
  rw [fiber,card_powersetCard]

private lemma small_support {F : Finset (Finset ℕ)} {k n : ℕ} (hk : 0 < k)
    (hF : F.card = n.choose k) (uni : ∀ A ∈ F, A.card = k) (sz : (F.sup id).card ≤ n) :
    (gen F).card = ∑ j ∈ Icc k n, n.choose j ∧
      ∃ T : Finset ℕ, T.card = n ∧ F = T.powersetCard k := by
  obtain ⟨T,hT,ht⟩ := Infinite.exists_superset_card_eq (F.sup id) n sz
  have hsub : F ⊆ T.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(le_sup (f := id) ha).trans hT, uni A ha⟩
  have he := eq_of_subset_of_card_le hsub (by rw [card_powersetCard,ht,hF])
  exact ⟨by rw [he,clique_card hk,ht], T,ht,he⟩


/-- If identifying a and b produces every k-subset of an n-set, lifting both
    copies of the identified point produces two different unions with the same image. -/
private lemma split_clique {F : Finset (Finset ℕ)} {k n a b : ℕ}
    (hk : 0 < k) (hkn : k < n) (ha : a ∈ F.sup id) (hb : b ∈ F.sup id) (hab : a ≠ b)
    (separate : ∀ A ∈ F, ¬ (a ∈ A ∧ b ∈ A))
    (hF : F.card = n.choose k) (uni : ∀ A ∈ F, A.card = k)
    (hsz : (F.sup id).card = n + 1)
    (hcount : (F.image (Finset.image (fun x => if x = b then a else x))).card = F.card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  let f : ℕ → ℕ := fun x => if x = b then a else x
  let U := F.sup id
  let T := U.image f
  have hT : T.card = n := by
    change (U.image (fun x => if x = b then a else x)).card = n
    rw [merged_support_card ha hb hab]
    omega
  have sub : F.image (Finset.image f) ⊆ T.powersetCard k := by
    intro X hX
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨image_subset_image (le_sup (f := id) hA),
      (no_pair_card (separate A hA)).trans (uni A hA)⟩
  have full := eq_of_subset_of_card_le sub (by rw [card_powersetCard,hT,hcount,hF])
  have haT : a ∈ T := mem_image.mpr ⟨a,ha,if_neg hab⟩
  let D := F.filter (fun B => a ∉ B ∧ b ∉ B)
  have no_a {s : Finset ℕ} (hs : s ∈ D) : a ∉ s := (mem_filter.mp hs).2.1
  have cover : T.erase a ⊆ D.sup id := by
    intro x hx
    obtain ⟨Y,hxY,hYT,hY⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr hx) (by simpa using (show 1 ≤ k by omega))
      (show k ≤ (T.erase a).card by rw [card_erase_of_mem haT,hT]; omega)
    have hm : Y ∈ F.image (Finset.image f) := by
      rw [full]
      exact mem_powersetCard.mpr ⟨hYT.trans (erase_subset ..),hY⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hm
    have miss : a ∉ C.image f := fun h => (mem_erase.mp (hYT h)).1 rfl
    have ca : a ∉ C := fun h => miss (mem_image.mpr ⟨a,h,if_neg hab⟩)
    have cb : b ∉ C := fun h => miss (mem_image.mpr ⟨b,h,if_pos rfl⟩)
    have hcD : C ∈ D := mem_filter.mpr ⟨hC,ca,cb⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp (singleton_subset_iff.mp hxY)
    have hz' : z ≠ b := fun e => cb (e ▸ hz)
    have : z = x := by simpa [f,hz'] using he
    exact Finset.mem_sup.mpr ⟨C,hcD,this ▸ hz⟩
  obtain ⟨A,hA,haA⟩ := Finset.mem_sup.mp ha
  obtain ⟨B,hB,hbB⟩ := Finset.mem_sup.mp hb
  let left := (insert A D).sup id
  let right := (insert B D).sup id
  have in_gen {C : Finset ℕ} (hc : C ∈ F) : (insert C D).sup id ∈ gen F :=
    mem_gen.mpr ⟨insert C D,insert_subset hc (filter_subset ..),⟨C,mem_insert_self ..⟩,rfl⟩
  have neq : left ≠ right := by
    have hla : a ∈ left := Finset.mem_sup.mpr ⟨A,mem_insert_self ..,haA⟩
    intro he
    rw [he] at hla
    obtain ⟨C,hC,hx⟩ := Finset.mem_sup.mp hla
    rcases mem_insert.mp hC with rfl | hc
    · exact separate _ hB ⟨hx,hbB⟩
    · exact no_a hc hx
  have whole {C : Finset ℕ} (hc : C ∈ F) (hac : a ∈ C.image f) :
      ((insert C D).sup id).image f = T := by
    apply Subset.antisymm (image_subset_image (sup_mono (insert_subset hc (filter_subset ..))))
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact image_subset_image (le_sup (f := id) (mem_insert_self C D)) hac
    · have hxb : x ≠ b := by
        obtain ⟨z,_,hz⟩ := mem_image.mp hx
        by_cases e : z = b
        · simp [f,e] at hz; omega
        · simp [f,e] at hz; omega
      have memD := cover (mem_erase.mpr ⟨hxa,hx⟩)
      exact mem_image.mpr ⟨x,(sup_mono (Finset.subset_insert C D) : D.sup id ≤ _ ) memD,if_neg hxb⟩
  have hsame : left.image f = right.image f :=
    (whole hA (mem_image.mpr ⟨a,haA,if_neg hab⟩)).trans
      (whole hB (mem_image.mpr ⟨b,hbB,if_pos rfl⟩)).symm
  have hlt : ((gen F).image (Finset.image f)).card < (gen F).card := by
    apply lt_of_le_of_ne card_image_le
    intro he
    exact neq (card_image_iff.mp he (in_gen hA) (in_gen hB) hsame)
  have bound := (card_le_card (projection_subset f F)).trans_lt hlt
  rwa [full,clique_card hk,hT] at bound


/-- Families on exactly n+1 points for which every identification destroys uniformity or a generator. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) →
    (F.sup id).card = n + 1 → (F.sup id).card ≤ n * k →
    (∀ a ∈ F.sup id, ∀ b ∈ F.sup id, a ≠ b →
      (∃ A ∈ F, a ∈ A ∧ b ∈ A) ∨
      (F.image (Finset.image (fun x => if x = b then a else x))).card < F.card) →
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card

/-- The same obstruction on more than n+1 points, up to the irredundant-cover bound. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) →
    n + 1 < (F.sup id).card → (F.sup id).card ≤ n * k →
    (∀ a ∈ F.sup id, ∀ b ∈ F.sup id, a ≠ b →
      (∃ A ∈ F, a ∈ A ∧ b ∈ A) ∨
      (F.image (Finset.image (fun x => if x = b then a else x))).card < F.card) →
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_75585.main := by
  intro h1 h2 n k hk hkn F size uni
  have strict : ∀ d : ℕ, ∀ G : Finset (Finset ℕ), (G.sup id).card = d →
      G.card = n.choose k → (∀ A ∈ G, A.card = k) → n < d →
      (∑ j ∈ Icc k n, n.choose j) < (gen G).card := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro G hd hg hu hlarge
      by_cases wide : n * k < d
      · exact large_support (by omega) hu (hd ▸ wide)
      have hk2 : 2 ≤ k := by
        by_contra! h
        have : k = 1 := by omega
        subst k
        simp at wide
        omega
      have not_same : k ≠ n := by
        rintro rfl
        rw [Nat.choose_self] at hg
        obtain ⟨A,rfl⟩ := card_eq_one.mp hg
        have hA := hu A (mem_singleton_self A)
        simp [hA] at hd
        omega
      by_cases near : n = k + 1
      · subst n
        rw [Nat.choose_succ_self_right] at hg
        have e : Icc k (k + 1) = {k, k + 1} := by
          ext j
          simp only [mem_Icc, mem_insert, mem_singleton]
          omega
        have h := codimension_one hk hg hu (by omega)
        simpa [e, Nat.choose_succ_self_right, Nat.add_assoc] using h
      have gap : k + 2 ≤ n := by omega
      by_cases stuck : ∀ a ∈ G.sup id, ∀ b ∈ G.sup id, a ≠ b →
          (∃ A ∈ G, a ∈ A ∧ b ∈ A) ∨
          (G.image (Finset.image (fun x => if x = b then a else x))).card < G.card
      · by_cases boundary : d = n + 1
        · exact h1 n k hk2 gap G hg hu (hd.trans boundary) (by omega) stuck
        · exact h2 n k hk2 gap G hg hu (by omega) (by omega) stuck
      · push Not at stuck
        obtain ⟨a,ha,b,hb,hab,hsep,hcount⟩ := stuck
        let f : ℕ → ℕ := fun x => if x = b then a else x
        let J := G.image (Finset.image f)
        have count : J.card = G.card := le_antisymm card_image_le hcount
        have sep : ∀ A ∈ G, ¬ (a ∈ A ∧ b ∈ A) := by grind
        have smaller : (J.sup id).card = d - 1 := by
          rw [show J.sup id = (G.sup id).image f from image_support f G,
            merged_support_card ha hb hab, hd]
        by_cases boundary : d = n + 1
        · exact split_clique hk (by omega) ha hb hab sep hg hu (hd.trans boundary) count
        · have hJ : ∀ A ∈ J, A.card = k := by
            intro A hA
            obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
            exact (no_pair_card (sep B hB)).trans (hu B hB)
          exact (ih (d-1) (by omega) J smaller (count.trans hg) hJ (by omega)).trans_le
            ((card_le_card (projection_subset f G)).trans card_image_le)
  by_cases small : (F.sup id).card ≤ n
  · obtain ⟨he,hT⟩ := small_support hk size uni small
    exact ⟨he.ge,fun _ => hT,fun _ => he⟩
  · have h := strict _ F rfl size uni (by omega)
    refine ⟨h.le, fun he => (h.ne he.symm).elim, ?_⟩
    rintro ⟨T,hT,hF⟩
    have hc : F.sup id ⊆ T := by
      rw [hF]
      exact Finset.sup_le fun A hA => (mem_powersetCard.mp hA).1
    exact (small ((card_le_card hc).trans_eq hT)).elim

end OMA.R_mo_75585_R2

namespace _Rollup_H1

/-! Counting inclusions between successive levels of a union-closed family. -/

open Finset
open OMA.S_mo_75585 (gen)

private lemma member_generated {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = A := by
  simp [gen,and_assoc]

private lemma closed_under_union {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (ha : A ∈ gen F) (hb : B ∈ gen F) : A ∪ B ∈ gen F := by
  obtain ⟨P,hP,hp,rfl⟩ := member_generated.mp ha
  obtain ⟨Q,hQ,_,rfl⟩ := member_generated.mp hb
  exact member_generated.mpr ⟨P ∪ Q,union_subset hP hQ,hp.mono subset_union_left,Finset.sup_union⟩

private lemma count_successors {F : Finset (Finset ℕ)} (j : ℕ) :
    let U := F.sup id
    let L := (gen F).filter (fun A => A.card = j)
    let K := (gen F).filter (fun A => A.card = j+1)
    L.card * (U.card-j) ≤ U.card.choose (j+1) + j * K.card := by
  classical
  intro U L K
  let T := U.powersetCard (j+1)
  have subsets {A : Finset ℕ} (ha : A ∈ gen F) : A ⊆ U := by
    obtain ⟨G,hG,_,rfl⟩ := member_generated.mp ha
    exact sup_mono hG
  have right (B : Finset ℕ) (hB : B ∈ T) :
      (L.filter (· ⊆ B)).card ≤ 1 + if B ∈ K then j else 0 := by
    have hBcard := (mem_powersetCard.mp hB).2
    by_cases h : B ∈ K
    · rw [if_pos h]
      have hs : L.filter (· ⊆ B) ⊆ B.powersetCard j := by
        intro A ha
        obtain ⟨ha,hAB⟩ := mem_filter.mp ha
        exact mem_powersetCard.mpr ⟨hAB,(mem_filter.mp ha).2⟩
      simpa [card_powersetCard,hBcard,Nat.choose_succ_self_right,Nat.add_comm] using card_le_card hs
    · rw [if_neg h,add_zero]
      apply card_le_one_iff.mpr
      intro A D hA hD
      obtain ⟨hA,hAB⟩ := mem_filter.mp hA
      obtain ⟨hD,hDB⟩ := mem_filter.mp hD
      obtain ⟨ha,hsA⟩ := mem_filter.mp hA
      obtain ⟨hd,hsD⟩ := mem_filter.mp hD
      by_contra ne
      have big : j < (A ∪ D).card := by
        by_contra! bad
        exact ne ((eq_of_subset_of_card_le subset_union_left (bad.trans_eq hsA.symm)).trans
          (eq_of_subset_of_card_le subset_union_right (bad.trans_eq hsD.symm)).symm)
      have eq : A ∪ D = B := eq_of_subset_of_card_le (union_subset hAB hDB) (by omega)
      exact h (mem_filter.mpr ⟨eq ▸ closed_under_union ha hd,hBcard⟩)
  have Ksub : K ⊆ T := by
    intro A ha
    obtain ⟨hA,hc⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨subsets hA,hc⟩
  have left (A : Finset ℕ) (ha : A ∈ L) :
      (T.filter (A ⊆ ·)).card = U.card - j := by
    obtain ⟨hA,hc⟩ := mem_filter.mp ha
    rw [card_filter_powersetCard_subset _ _ _ (subsets hA) (by omega),hc]
    simp
  have swap :
      (∑ A ∈ L, (T.filter (A ⊆ ·)).card) = ∑ B ∈ T, (L.filter (· ⊆ B)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have bounds := sum_le_sum right
  have hfilter : T.filter (· ∈ K) = K := by ext B; simp; exact fun h => Ksub h
  calc
    L.card * (U.card - j) = ∑ A ∈ L, (T.filter (A ⊆ ·)).card := (sum_const_nat left).symm
    _ = ∑ B ∈ T, (L.filter (· ⊆ B)).card := swap
    _ ≤ ∑ B ∈ T, (1 + if B ∈ K then j else 0) := bounds
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, hfilter]
      simp [T,card_powersetCard,Nat.mul_comm]

/-- A full additional point in the support forces a strict gain in the number of unions. -/
private lemma extra_point {F : Finset (Finset ℕ)} {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hs : F.card = n.choose k)
    (hu : ∀ A ∈ F, A.card = k) (hU : (F.sup id).card = n+1) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  let layer := fun j => (gen F).filter (fun A => A.card = j)
  have levels : ∀ j, k ≤ j → j ≤ n → n.choose j ≤ (layer j).card := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [← hs]
      exact card_le_card (fun A hA => mem_filter.mpr
        ⟨member_generated.mpr ⟨{A},by simpa,by simp,by simp⟩,hu A hA⟩)
    | succ j hj ih =>
      intro hn
      have ih' := ih (by omega)
      have inc := count_successors (F := F) j
      change (layer j).card * ((F.sup id).card - j) ≤
        (F.sup id).card.choose (j+1) + j * (layer (j+1)).card at inc
      rw [hU] at inc
      have pascal := Nat.choose_succ_right_eq n j
      have diff : n+1-j = (n-j)+1 := by omega
      have ident : n.choose j * (n+1-j) = (n+1).choose (j+1) + j * n.choose (j+1) := by
        rw [diff,Nat.choose_succ_succ]
        nlinarith only [pascal]
      have step := (Nat.mul_le_mul_right (n+1-j) ih').trans inc
      rw [ident] at step
      exact Nat.le_of_mul_le_mul_left (by omega : j * n.choose (j+1) ≤ j * (layer (j+1)).card) (by omega)
  have nonempty : F.Nonempty := card_pos.mp (hs ▸ Nat.choose_pos hkn)
  let below := (gen F).filter (fun A => A.card ≤ n)
  have ssum : (∑ j ∈ Icc k n, (layer j).card) ≤ below.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro A hA
    obtain ⟨hA,hj⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hA,(mem_Icc.mp hj).2⟩
  have top : F.sup id ∈ gen F := member_generated.mpr ⟨F,Subset.rfl,nonempty,rfl⟩
  have proper : below ⊂ gen F := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset ..,?_⟩
    intro eq
    have hle := (mem_filter.mp (eq ▸ top : F.sup id ∈ below)).2
    omega
  exact ((sum_le_sum (fun j hj => levels j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)).trans ssum).trans_lt
    (card_lt_card proper)

theorem sol : OMA.R_mo_75585_R2.H1 := by
  intro n k hk hkn F hs hu hU _ _
  exact extra_point (by omega) (by omega) hs hu hU
end _Rollup_H1

namespace _Rollup_H2

open Finset
open OMA.S_mo_75585 (gen)

namespace OMA.Mo75585H2

/-- The union of all generators that avoid the chosen coordinates. -/
def avoid (F : Finset (Finset ℕ)) (T : Finset ℕ) : Finset ℕ :=
  (F.filter (fun A => Disjoint A T)).sup id

theorem mem_gen_iff {F : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = X := by
  simp [gen, and_assoc]

theorem avoid_disjoint (F : Finset (Finset ℕ)) (T : Finset ℕ) :
    Disjoint (avoid F T) T := by
  rw [Finset.disjoint_left]
  intro x hx hxT
  obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hA).2 hxA hxT

theorem disjoint_iff_subset_avoid {F : Finset (Finset ℕ)} {A T : Finset ℕ} (hA : A ∈ F) :
    Disjoint A T ↔ A ⊆ avoid F T := by
  constructor
  · intro h x hx
    exact Finset.mem_sup.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h⟩, hx⟩
  · intro h
    exact (avoid_disjoint F T).mono_left h

theorem avoid_union_congr {F : Finset (Finset ℕ)} {T T' : Finset ℕ}
    (h : avoid F T = avoid F T') (W : Finset ℕ) :
    avoid F (T ∪ W) = avoid F (T' ∪ W) := by
  unfold avoid
  congr 1
  ext A
  by_cases hA : A ∈ F
  · have he : Disjoint A T ↔ Disjoint A T' := by
      rw [disjoint_iff_subset_avoid hA, disjoint_iff_subset_avoid hA, h]
    simp [hA, Finset.disjoint_union_right, he]
  · simp [hA]

theorem avoid_compl_of_generated {F : Finset (Finset ℕ)} {X : Finset ℕ}
    (hX : X ∈ gen F) : avoid F (F.sup id \ X) = X := by
  obtain ⟨G, hG, _, rfl⟩ := mem_gen_iff.mp hX
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    obtain ⟨hAF, hAd⟩ := Finset.mem_filter.mp hA
    by_contra h
    exact Finset.disjoint_left.mp hAd hxA (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sup.mpr ⟨A, hAF, hxA⟩, h⟩)
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    apply Finset.mem_sup.mpr
    refine ⟨A, Finset.mem_filter.mpr ⟨hG hA, Finset.disjoint_left.mpr ?_⟩, hxA⟩
    intro y hy hy'
    exact (Finset.mem_sdiff.mp hy').2 (Finset.mem_sup.mpr ⟨A, hA, hy⟩)

private theorem colex_union_lt {T T' W : Finset ℕ} (h : toColex T' < toColex T)
    (hd : Disjoint T W) : toColex (T' ∪ W) < toColex (T ∪ W) := by
  rw [← Finset.Colex.toColex_sdiff_lt_toColex_sdiff
    (u := W) Finset.subset_union_right Finset.subset_union_right]
  rw [Finset.union_sdiff_right, Finset.union_sdiff_right,
    Finset.sdiff_eq_self_of_disjoint hd]
  exact (Finset.Colex.toColex_le_toColex_of_subset Finset.sdiff_subset).trans_lt h

/-- For each nonempty avoided union keep one representative, minimal in colex order. -/
noncomputable def reps (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (F.sup id).powerset.filter (fun T => (avoid F T).Nonempty ∧
    ∀ T' ⊆ F.sup id, avoid F T' = avoid F T → toColex T ≤ toColex T')

theorem mem_reps_iff {F : Finset (Finset ℕ)} {T : Finset ℕ} :
    T ∈ reps F ↔ T ⊆ F.sup id ∧ (avoid F T).Nonempty ∧
      ∀ T' ⊆ F.sup id, avoid F T' = avoid F T → toColex T ≤ toColex T' := by
  classical
  simp [reps]

theorem reps_down {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hT : T ∈ reps F) (hST : S ⊆ T) : S ∈ reps F := by
  obtain ⟨hTF, hne, hmin⟩ := mem_reps_iff.mp hT
  have hm : avoid F T ⊆ avoid F S := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_sup.mp hx
    obtain ⟨hAF, hAd⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_sup.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hAd.mono_right hST⟩, hxA⟩
  refine mem_reps_iff.mpr ⟨hST.trans hTF, hne.mono hm, ?_⟩
  intro S' hS' he
  by_contra! hh
  let W := T \ S
  have hW : W ⊆ F.sup id := Finset.sdiff_subset.trans hTF
  have he' : S ∪ W = T := Finset.union_sdiff_of_subset hST
  have hlt := colex_union_lt (W := W) hh
    (Finset.disjoint_sdiff : Disjoint S (T \ S))
  rw [he'] at hlt
  exact (not_lt_of_ge (hmin (S' ∪ W)
    (Finset.union_subset hS' hW) ((avoid_union_congr he W).trans (congrArg _ he')))) hlt

theorem avoid_injOn_reps (F : Finset (Finset ℕ)) : Set.InjOn (avoid F) (reps F : Set (Finset ℕ)) := by
  intro S hS T hT he
  obtain ⟨hSF, _, hSm⟩ := mem_reps_iff.mp hS
  obtain ⟨hTF, _, hTm⟩ := mem_reps_iff.mp hT
  exact toColex.injective (le_antisymm (hSm _ hTF he.symm) (hTm _ hSF he))

theorem reps_card_eq {F : Finset (Finset ℕ)}
    (hF : ∀ A ∈ F, A.Nonempty) : (reps F).card = (gen F).card := by
  classical
  have himage : (reps F).image (avoid F) = gen F := by
    ext X
    constructor
    · intro h
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
      refine mem_gen_iff.mpr ⟨F.filter (fun A => Disjoint A T), filter_subset _ _, ?_, rfl⟩
      obtain ⟨x, hx⟩ := (mem_reps_iff.mp hT).2.1
      obtain ⟨A, hA, _⟩ := Finset.mem_sup.mp hx
      exact ⟨A, hA⟩
    · intro hX
      let Q := (F.sup id).powerset.filter (fun T => avoid F T = X)
      have hQ : Q.Nonempty := ⟨F.sup id \ X, by
        simp [Q, Finset.sdiff_subset, avoid_compl_of_generated hX]⟩
      obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image Q toColex hQ
      obtain ⟨hTF, he⟩ := Finset.mem_filter.mp hT
      apply Finset.mem_image.mpr
      refine ⟨T, mem_reps_iff.mpr ⟨Finset.mem_powerset.mp hTF, ?_, ?_⟩, he⟩
      · rw [he]
        obtain ⟨G, hGF, ⟨A, hA⟩, rfl⟩ := mem_gen_iff.mp hX
        obtain ⟨x, hxA⟩ := hF A (hGF hA)
        exact ⟨x, Finset.mem_sup.mpr ⟨A, hA, hxA⟩⟩
      · intro T' hT' he'
        exact hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT', he'.trans he⟩)
  rw [← himage, Finset.card_image_of_injOn (avoid_injOn_reps F)]

theorem subset_gen (F : Finset (Finset ℕ)) : F ⊆ gen F := by
  intro A hA
  exact mem_gen_iff.mpr ⟨{A}, Finset.singleton_subset_iff.mpr hA, by simp, by simp⟩

/-- Every nonempty generated union has a colex-minimal representative. -/
theorem exists_rep {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hne : A.Nonempty) (hA : A ∈ gen F) : ∃ T ∈ reps F, avoid F T = A := by
  classical
  let Q := (F.sup id).powerset.filter (fun T => avoid F T = A)
  have hQ : Q.Nonempty := ⟨F.sup id \ A, by
    simp [Q, Finset.sdiff_subset, avoid_compl_of_generated hA]⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image Q toColex hQ
  obtain ⟨hTF, he⟩ := Finset.mem_filter.mp hT
  refine ⟨T, mem_reps_iff.mpr ⟨Finset.mem_powerset.mp hTF, he.symm ▸ hne, ?_⟩, he⟩
  intro T' hT' he'
  exact hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT', he'.trans he⟩)


private def pairWeight (k r : ℕ) : ℚ := ((k + r).choose k : ℚ)⁻¹

private theorem choose_denom_pos (k r : ℕ) : (0 : ℚ) < ((k + r).choose k : ℚ) :=
  by exact_mod_cast Nat.choose_pos (Nat.le_add_right k r)

private theorem pairWeight_pos (k r : ℕ) : 0 < pairWeight k r :=
  inv_pos.mpr (choose_denom_pos k r)

private theorem pairWeight_le_one (k r : ℕ) : pairWeight k r ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast (show 1 ≤ (k + r).choose k from Nat.choose_pos (Nat.le_add_right k r))

private theorem pairWeight_step (k r : ℕ) :
    ((r : ℚ) + 1) * pairWeight k r =
      ((k : ℚ) + r + 1) * pairWeight k (r + 1) := by
  have h := Nat.choose_mul_succ_eq (k + r) k
  rw [show k + r + 1 - k = r + 1 by omega] at h
  have hh := congrArg (fun t : ℕ => (t : ℚ)) h
  push_cast at hh
  unfold pairWeight
  field_simp [(choose_denom_pos k r).ne', (choose_denom_pos k (r + 1)).ne']
  rw [mul_comm ((r : ℚ) + 1) (((k + (r + 1)).choose k : ℚ))]
  simpa only [Nat.add_assoc] using hh.symm

private theorem erase_weight_sum {U A B : Finset ℕ} {k : ℕ}
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (hk : A.card = k) (hb : B.Nonempty) :
    (∑ x ∈ U, if x ∉ A then pairWeight k (B.erase x).card else 0) =
      (U.card : ℚ) * pairWeight k B.card := by
  classical
  have hBU : B ⊆ U \ A := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hB hx, fun h => Finset.disjoint_left.mp hAB h hx⟩
  let D := (U \ A) \ B
  have he : D ∪ B = U \ A := Finset.sdiff_union_of_subset hBU
  have hDB : Disjoint D B := Finset.sdiff_disjoint
  have hfilter : U.filter (· ∉ A) = U \ A := by ext; simp
  have hD : D.card + B.card + k = U.card := by
    rw [Finset.card_sdiff_add_card_eq_card hBU, ← hk, Finset.card_sdiff_add_card_eq_card hA]
  have hDq := congrArg (fun t : ℕ => (t : ℚ)) hD
  push_cast at hDq
  obtain ⟨r, hr⟩ : ∃ r, B.card = r + 1 := ⟨B.card - 1, by have := Finset.card_pos.mpr hb; omega⟩
  rw [← Finset.sum_filter, hfilter, ← he, Finset.sum_union hDB]
  have h₁ : (∑ x ∈ D, pairWeight k (B.erase x).card) =
      (D.card : ℚ) * pairWeight k B.card := by
    calc
      _ = ∑ _x ∈ D, pairWeight k B.card := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
      _ = _ := by simp
  have h₂ : (∑ x ∈ B, pairWeight k (B.erase x).card) =
      (B.card : ℚ) * pairWeight k r := by
    calc
      _ = ∑ _x ∈ B, pairWeight k r := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.card_erase_of_mem hx, hr, Nat.add_sub_cancel]
      _ = _ := by simp
  rw [h₁, h₂, hr]
  push_cast
  rw [pairWeight_step, ← add_mul]
  congr 1
  rw [hr] at hDq
  push_cast at hDq
  linarith only [hDq]

/-- The fixed-left-size Bollobás set pairs inequality. The proof averages over
the final point of an ordering by deleting it from the pairs that remain. -/
theorem bollobas_weight {ι : Type*} {k : ℕ} (U : Finset ℕ) (I : Finset ι)
    (A B : ι → Finset ℕ) (ha : ∀ i ∈ I, (A i).card = k)
    (hA : ∀ i ∈ I, A i ⊆ U) (hB : ∀ i ∈ I, B i ⊆ U)
    (hd : ∀ i ∈ I, Disjoint (A i) (B i))
    (hx : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    (∑ i ∈ I, pairWeight k (B i).card) ≤ 1 := by
  classical
  induction U using Finset.strongInduction generalizing I B with
  | H U ih =>
    by_cases h₀ : ∃ i ∈ I, B i = ∅
    · obtain ⟨i, hi, hBi⟩ := h₀
      have hI : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
        by_contra hji
        exact hx j hj i hi hji (by simp [hBi])⟩
      simp [hI, pairWeight_le_one]
    · have hb : ∀ i ∈ I, (B i).Nonempty := fun i hi =>
        Finset.nonempty_iff_ne_empty.mpr (fun h => h₀ ⟨i, hi, h⟩)
      by_cases hI : I.Nonempty
      · obtain ⟨i, hi⟩ := hI
        have hU : U.Nonempty := (hb i hi).mono (hB i hi)
        let J := fun x => I.filter (fun i => x ∉ A i)
        have hs (x : ℕ) (hxU : x ∈ U) :
            (∑ j ∈ J x, pairWeight k ((B j).erase x).card) ≤ 1 := by
          have hf {j : ι} (hj : j ∈ J x) : j ∈ I ∧ x ∉ A j := Finset.mem_filter.mp hj
          apply ih (U.erase x) (Finset.erase_ssubset hxU) (J x) (fun j => (B j).erase x)
          · exact fun j hj => ha j (hf hj).1
          · intro j hj y hy
            exact Finset.mem_erase.mpr ⟨fun e => (hf hj).2 (e ▸ hy), hA j (hf hj).1 hy⟩
          · intro j hj y hy
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
              hB j (hf hj).1 (Finset.mem_erase.mp hy).2⟩
          · exact fun j hj => (hd j (hf hj).1).mono_right (Finset.erase_subset ..)
          · intro j hj l hl hne hdis
            apply hx j (hf hj).1 l (hf hl).1 hne
            exact Finset.disjoint_left.mpr fun y hy hz => Finset.disjoint_left.mp hdis hy
              (Finset.mem_erase.mpr ⟨fun e => (hf hj).2 (e ▸ hy), hz⟩)
        have hsum : (∑ x ∈ U, ∑ j ∈ J x, pairWeight k ((B j).erase x).card) ≤ (U.card : ℚ) := by
          calc
            _ ≤ ∑ _x ∈ U, (1 : ℚ) := Finset.sum_le_sum hs
            _ = _ := by simp
        simp only [J, Finset.sum_filter] at hsum
        rw [Finset.sum_comm, Finset.sum_congr rfl (fun j hj =>
          erase_weight_sum (hA j hj) (hB j hj) (hd j hj) (ha j hj) (hb j hj)),
          ← Finset.mul_sum] at hsum
        have hu : (0 : ℚ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
        exact (mul_le_mul_iff_of_pos_left hu).mp (by simpa only [mul_one] using hsum)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

private theorem pairWeight_diff {k : ℕ} (r : ℕ) :
    pairWeight k r - pairWeight k (r + 1) =
      (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) := by
  apply (eq_div_iff (by positivity : (r : ℚ) + 1 ≠ 0)).mpr
  linarith only [pairWeight_step k r]

private theorem pairWeight_next_lt {k : ℕ} (hk : 0 < k) (r : ℕ) :
    pairWeight k (r + 1) < pairWeight k r := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hpos : 0 < (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) := by
    positivity [pairWeight_pos k (r + 1)]
  linarith only [pairWeight_diff (k := k) r, hpos]

private theorem pairWeight_slope_strict {k : ℕ} (hk : 0 < k) :
    StrictMono fun r => pairWeight k (r + 1) - pairWeight k r := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have h₁ : (r : ℚ) + 1 ≤ ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; linarith
  have h₂ : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  have hlt :
      (k : ℚ) * pairWeight k (r + 1 + 1) / ((↑(r + 1) : ℚ) + 1) <
        (k : ℚ) * pairWeight k (r + 1) / ((r : ℚ) + 1) :=
    (div_le_div_of_nonneg_left (by positivity [pairWeight_pos k (r + 1 + 1)]) h₂ h₁).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pairWeight_next_lt hk (r + 1)) hkq) h₂)
  linarith only [pairWeight_diff (k := k) r, pairWeight_diff (k := k) (r + 1), hlt]

private def chooseTransform (f : ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range (r + 1), (r.choose j : ℚ) * f j

private theorem chooseTransform_step (f : ℕ → ℚ) (r : ℕ) :
    chooseTransform f (r + 1) = chooseTransform f r + chooseTransform (fun j => f (j + 1)) r := by
  have hshift : (∑ j ∈ range (r + 1), (r.choose (j + 1) : ℚ) * f (j + 1)) + f 0 =
      chooseTransform f r := by
    unfold chooseTransform
    rw [show (∑ j ∈ range (r + 1), (r.choose (j + 1) : ℚ) * f (j + 1)) + f 0 =
      ∑ j ∈ range (r + 1 + 1), (r.choose j : ℚ) * f j by
      rw [Finset.sum_range_succ' (fun j => (r.choose j : ℚ) * f j) (r + 1)]; simp]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r + 1)]
    simp
  unfold chooseTransform at hshift ⊢
  rw [Finset.sum_range_succ' (fun j => ((r + 1).choose j : ℚ) * f j) (r + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ', Nat.cast_add,
    add_mul, Finset.sum_add_distrib]
  linarith only [hshift]

private theorem chooseTransform_mono {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    Monotone (chooseTransform f) := by
  intro a b hab
  unfold chooseTransform
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab))
    (fun i _ _ => mul_nonneg (by positivity) (hf i))).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_choose i hab) (hf i))

private def pairMass (k r : ℕ) : ℚ := chooseTransform (pairWeight k) r

private theorem pairMass_slope_pos (k r : ℕ) :
    0 < pairMass k (r + 1) - pairMass k r := by
  rw [pairMass, pairMass, chooseTransform_step, add_sub_cancel_left]
  unfold chooseTransform
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (by positivity) (pairWeight_pos k (j + 1)).le
  · refine ⟨0, by simp, ?_⟩
    simpa using pairWeight_pos k 1

private theorem pairMass_slope_mono (k : ℕ) :
    Monotone fun r => pairMass k (r + 1) - pairMass k r := by
  have he (r : ℕ) : pairMass k (r + 1) - pairMass k r = chooseTransform (fun j => pairWeight k (j + 1)) r := by
    simp only [pairMass, chooseTransform_step (pairWeight k) r, add_sub_cancel_left]
  simp only [he]
  exact chooseTransform_mono fun j => (pairWeight_pos k (j + 1)).le

private theorem interval_slope (f : ℕ → ℚ) (s : ℚ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → s ≤ f (j + 1) - f j) :
    f a + ((b : ℚ) - a) * s ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h₁ := ih (fun j hja hjb => h j hja (Nat.lt_succ_of_lt hjb))
    have h₂ := h b hb (Nat.lt_succ_self b)
    push_cast
    linarith only [h₁, h₂]

private theorem supporting_slope (f : ℕ → ℚ) (h : Monotone fun j => f (j + 1) - f j)
    (a b : ℕ) : f a + ((b : ℚ) - a) * (f (a + 1) - f a) ≤ f b := by
  by_cases hab : a ≤ b
  · exact interval_slope f _ hab (fun _ haj _ => h haj)
  · have hh := interval_slope (fun j => -f j) (-(f (a + 1) - f a)) (Nat.le_of_lt (Nat.lt_of_not_ge hab))
        (fun j _ hj => by have := h hj.le; linarith)
    linarith only [hh]

private theorem supporting_slope_left_strict (f : ℕ → ℚ)
    (h : StrictMono fun j => f (j + 1) - f j) {a b : ℕ} (hb : b < a) :
    f a + ((b : ℚ) - a) * (f (a + 1) - f a) < f b := by
  have h₁ := supporting_slope f h.monotone a (b + 1)
  have h₂ := h hb
  push_cast at h₁
  linarith only [h₁, h₂]

private theorem pairMass_at (k t : ℕ) :
    ((k + t).choose k : ℚ) * pairMass k t =
      ((∑ j ∈ Icc k (k + t), (k + t).choose j : ℕ) : ℚ) := by
  rw [pairMass, chooseTransform, Finset.mul_sum]
  push_cast
  calc
    (∑ j ∈ range (t + 1), ((k + t).choose k : ℚ) * ((t.choose j : ℚ) * pairWeight k j)) =
        ∑ j ∈ range (t + 1), ((k + t).choose (k + j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hq : (((k + t).choose (k + j) : ℚ) * ((k + j).choose k : ℚ)) =
          ((k + t).choose k : ℚ) * (t.choose j : ℚ) := by
        exact_mod_cast (by simpa using
          (Nat.choose_mul (n := k + t) (k := k + j) (s := k) (Nat.le_add_right k j)))
      rw [← mul_assoc, ← hq, pairWeight, mul_assoc, mul_inv_cancel₀ (choose_denom_pos k j).ne', mul_one]
    _ = _ := by
      apply Finset.sum_bij (fun j _ => k + j)
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro a ha
        have ha' := Finset.mem_Icc.mp ha
        exact ⟨a - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intros; rfl

private theorem pairMass_balance {ι : Type*} (I : Finset ι) {k t : ℕ}
    (hk : 0 < k) (hI : I.card = (k + t).choose k) (r : ι → ℕ)
    (hw : (∑ i ∈ I, pairWeight k (r i)) ≤ 1)
    (hm : (∑ i ∈ I, pairMass k (r i)) ≤ (I.card : ℚ) * pairMass k t) :
    (∀ i ∈ I, r i = t) ∧
      (∑ i ∈ I, pairMass k (r i)) = (I.card : ℚ) * pairMass k t := by
  let S := ∑ i ∈ I, ((r i : ℚ) - t)
  let a := pairWeight k (t + 1) - pairWeight k t
  let b := pairMass k (t + 1) - pairMass k t
  have ha : a < 0 := sub_neg.mpr (pairWeight_next_lt hk t)
  have hb : 0 < b := pairMass_slope_pos k t
  have hbase : (I.card : ℚ) * pairWeight k t = 1 := by
    rw [hI, pairWeight, mul_inv_cancel₀ (choose_denom_pos k t).ne']
  have sw : ∑ i ∈ I, (pairWeight k t + ((r i : ℚ) - t) * a) = 1 + S * a := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, nsmul_eq_mul, hbase, S]
  have sm : ∑ i ∈ I, (pairMass k t + ((r i : ℚ) - t) * b) =
      (I.card : ℚ) * pairMass k t + S * b := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, nsmul_eq_mul, S]
  have hwp (i : ι) : pairWeight k t + ((r i : ℚ) - t) * a ≤ pairWeight k (r i) :=
    supporting_slope _ (pairWeight_slope_strict hk).monotone _ _
  have hmp (i : ι) : pairMass k t + ((r i : ℚ) - t) * b ≤ pairMass k (r i) :=
    supporting_slope _ (pairMass_slope_mono k) _ _
  have hsw : 1 + S * a ≤ ∑ i ∈ I, pairWeight k (r i) := sw ▸ Finset.sum_le_sum fun i _ => hwp i
  have hsm : (I.card : ℚ) * pairMass k t + S * b ≤ ∑ i ∈ I, pairMass k (r i) :=
    sm ▸ Finset.sum_le_sum (fun i _ => hmp i)
  have hs₁ : 0 ≤ S := by
    by_contra! hS
    have hp := mul_pos_of_neg_of_neg hS ha
    linarith only [hw, hsw, hp]
  have hs₂ : S ≤ 0 := by
    by_contra! hS
    have hp := mul_pos hS hb
    linarith only [hm, hsm, hp]
  have he := le_antisymm hs₂ hs₁
  have hge : ∀ i ∈ I, t ≤ r i := by
    intro i hi
    by_contra! hil
    have hlt := supporting_slope_left_strict _ (pairWeight_slope_strict hk) hil
    have hl : (∑ j ∈ I, (pairWeight k t + ((r j : ℚ) - t) * a)) <
        ∑ j ∈ I, pairWeight k (r j) :=
      Finset.sum_lt_sum (fun j _ => hwp j) ⟨i, hi, hlt⟩
    rw [sw, he, zero_mul, add_zero] at hl
    exact (not_lt_of_ge hw) hl
  refine ⟨?_, by rw [he, zero_mul, add_zero] at hsm; exact le_antisymm hm hsm⟩
  intro i hi
  by_contra hne
  have hit : t < r i := lt_of_le_of_ne (hge i hi) (Ne.symm hne)
  have hl : (∑ _j ∈ I, (0 : ℚ)) < ∑ j ∈ I, ((r j : ℚ) - t) :=
    Finset.sum_lt_sum (fun j hj => sub_nonneg.mpr (by exact_mod_cast hge j hj))
      ⟨i, hi, sub_pos.mpr (by exact_mod_cast hit)⟩
  have hS : 0 < S := by simpa only [Finset.sum_const_zero, S] using hl
  exact (not_lt_of_ge he.le) hS

private theorem mass_sdiff (k : ℕ) (T : Finset ℕ) :
    (∑ R ∈ T.powerset, pairWeight k (T \ R).card) = pairMass k T.card := by
  classical
  have hs {R : Finset ℕ} (hR : R ∈ T.powerset) : T \ (T \ R) = R := by
    have hsub := Finset.mem_powerset.mp hR
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  have he : (∑ R ∈ T.powerset, pairWeight k (T \ R).card) =
      ∑ R ∈ T.powerset, pairWeight k R.card := by
    apply Finset.sum_bij (fun R _ => T \ R)
    · exact fun R _ => Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro R hR S hS hh
      rw [← hs hR, ← hs hS, hh]
    · intro R hR
      exact ⟨T \ R, Finset.mem_powerset.mpr Finset.sdiff_subset, hs hR⟩
    · intros; rfl
  rw [he, Finset.sum_powerset T (fun R => pairWeight k R.card)]
  unfold pairMass chooseTransform
  simp_rw [Finset.sum_powersetCard, nsmul_eq_mul]

private def faceWeight (F : Finset (Finset ℕ)) (T : Finset ℕ → Finset ℕ)
    (k : ℕ) (R : Finset ℕ) : ℚ :=
  ∑ A ∈ F.filter (fun A => R ⊆ T A), pairWeight k (T A \ R).card

private theorem faceWeight_le {F : Finset (Finset ℕ)} {T : Finset ℕ → Finset ℕ}
    {k : ℕ} {U : Finset ℕ} (hu : ∀ A ∈ F, A.card = k)
    (hA : ∀ A ∈ F, A ⊆ U) (hT : ∀ A ∈ F, T A ⊆ U)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    (R : Finset ℕ) : faceWeight F T k R ≤ 1 := by
  classical
  apply bollobas_weight U _ id (fun A => T A \ R)
  · exact fun A h => hu A (Finset.mem_filter.mp h).1
  · exact fun A h => hA A (Finset.mem_filter.mp h).1
  · exact fun A h => Finset.sdiff_subset.trans (hT A (Finset.mem_filter.mp h).1)
  · exact fun A h => (hd A (Finset.mem_filter.mp h).1).mono_right Finset.sdiff_subset
  · intro A h₁ B h₂ hne hdis
    have hAR := (hd A (Finset.mem_filter.mp h₁).1).mono_right (Finset.mem_filter.mp h₁).2
    apply hx A (Finset.mem_filter.mp h₁).1 B (Finset.mem_filter.mp h₂).1 hne
    exact Finset.disjoint_left.mpr fun x hxA hxB => Finset.disjoint_left.mp hdis hxA
      (Finset.mem_sdiff.mpr ⟨hxB, fun hxR => Finset.disjoint_left.mp hAR hxA hxR⟩)

private theorem sum_faceWeight {F D : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) (k : ℕ)
    (hD : ∀ A ∈ F, ∀ R ⊆ T A, R ∈ D) :
    (∑ R ∈ D, faceWeight F T k R) = ∑ A ∈ F, pairMass k (T A).card := by
  classical
  simp only [faceWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [← Finset.sum_filter]
  have he : D.filter (fun R => R ⊆ T A) = (T A).powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨hD A hA R h, h⟩⟩
  rw [he, mass_sdiff]

private theorem local_swap {F : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) {k t : ℕ}
    (hu : ∀ A ∈ F, A.card = k) (ht : ∀ A ∈ F, (T A).card = t)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    {A : Finset ℕ} (hA : A ∈ F) {x y : ℕ} (hxt : x ∈ T A) (hyA : y ∈ A)
    (hwt : faceWeight F T k ((T A).erase x) = 1) :
    ∃ B ∈ F, T B = insert y ((T A).erase x) ∧ B ∪ T B = A ∪ T A := by
  classical
  let R := (T A).erase x
  let S := F.filter (fun B => R ⊆ T B)
  have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hA, Finset.erase_subset ..⟩
  have hSf : ∀ B ∈ S, B ∈ F ∧ R ⊆ T B := fun _ h => Finset.mem_filter.mp h
  have hsize (B : Finset ℕ) (hB : B ∈ S) : (T B \ R).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hSf B hB).2, ht B (hSf B hB).1]
    have hr : R.card = t - 1 := by rw [Finset.card_erase_of_mem hxt, ht A hA]
    have hpos := Finset.card_pos.mpr (show (T A).Nonempty from ⟨x, hxt⟩)
    rw [ht A hA] at hpos
    omega
  have hs : ∀ B : Finset ℕ, ∃ p : ℕ, B ∈ S → T B \ R = {p} := by
    intro B
    by_cases hB : B ∈ S
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hsize B hB)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => (hB h).elim⟩
  choose p hp using hs
  have hTR (B : Finset ℕ) (hB : B ∈ S) : T B = insert (p B) R := by
    have h := Finset.sdiff_union_of_subset (hSf B hB).2
    rw [hp B hB, Finset.singleton_union] at h
    exact h.symm
  have hpinj : Set.InjOn p (S : Set (Finset ℕ)) := by
    intro B hB C hC h
    by_contra hne
    have he : T B = T C := by rw [hTR B hB, hTR C hC, h]
    exact hx B (hSf B hB).1 C (hSf C hC).1 hne (he ▸ hd B (hSf B hB).1)
  have hchoose : (k + 1).choose k = k + 1 := Nat.choose_succ_self_right k
  have hweight : (S.card : ℚ) * pairWeight k 1 = 1 := by
    change (∑ B ∈ S, pairWeight k (T B \ R).card) = 1 at hwt
    rw [Finset.sum_congr rfl (fun B hB => by rw [hsize B hB])] at hwt
    simpa only [Finset.sum_const, nsmul_eq_mul] using hwt
  have hcardS : S.card = k + 1 := by
    unfold pairWeight at hweight
    rw [← div_eq_mul_inv, div_eq_iff (choose_denom_pos k 1).ne', one_mul, hchoose] at hweight
    exact_mod_cast hweight
  let E := S.image p
  have hE (B : Finset ℕ) (hB : B ∈ S) : E = insert (p B) B := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hz
      by_cases hCB : C = B
      · simp [hCB]
      apply Finset.mem_insert_of_mem
      have hh := hx B (hSf B hB).1 C (hSf C hC).1 (fun e => hCB e.symm)
      have hBR := (hd B (hSf B hB).1).mono_right (hSf B hB).2
      rw [hTR C hC] at hh
      by_contra hn
      apply hh
      exact Finset.disjoint_left.mpr fun w hw hw' => by
        rcases Finset.mem_insert.mp hw' with h | h
        · exact hn (h ▸ hw)
        · exact Finset.disjoint_left.mp hBR hw h
    · have hn : p B ∉ B := fun hb =>
         Finset.disjoint_left.mp (hd B (hSf B hB).1) hb (by rw [hTR B hB]; simp)
      rw [Finset.card_insert_of_notMem hn, hu B (hSf B hB).1,
        Finset.card_image_of_injOn hpinj, hcardS]
  have hyE : y ∈ E := by rw [hE A hAS]; exact Finset.mem_insert_of_mem hyA
  obtain ⟨B, hB, hy⟩ := Finset.mem_image.mp hyE
  have hunion (C : Finset ℕ) (hC : C ∈ S) : C ∪ T C = E ∪ R := by
    rw [hTR C hC, hE C hC]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  exact ⟨B, (hSf B hB).1, (hTR B hB).trans (by rw [hy]), (hunion B hB).trans (hunion A hAS).symm⟩

private theorem support_of_full_faces {F D : Finset (Finset ℕ)} (T : Finset ℕ → Finset ℕ) {k t : ℕ}
    (hf : F.card = (k + t).choose k)
    (hu : ∀ A ∈ F, A.card = k) (ht : ∀ A ∈ F, (T A).card = t)
    (hd : ∀ A ∈ F, Disjoint A (T A))
    (hx : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A (T B))
    (hD : ∀ A ∈ F, ∀ R ⊆ T A, R ∈ D)
    (hfull : ∀ R ∈ D, faceWeight F T k R = 1) :
    (F.sup id).card ≤ k + t := by
  classical
  have hne : F.Nonempty := Finset.card_pos.mp (hf ▸ Nat.choose_pos (Nat.le_add_right k t))
  obtain ⟨A₀, hA₀⟩ := hne
  let U := A₀ ∪ T A₀
  have hU : U.card = k + t := by
    rw [Finset.card_union_of_disjoint (hd A₀ hA₀), hu A₀ hA₀, ht A₀ hA₀]
  let S := F.filter (fun A => A ∪ T A = U)
  have hAS : A₀ ∈ S := Finset.mem_filter.mpr ⟨hA₀, rfl⟩
  have hS {A : Finset ℕ} (hA : A ∈ S) : A ∈ F ∧ A ∪ T A = U := Finset.mem_filter.mp hA
  have hsurj : Set.SurjOn T (S : Set (Finset ℕ)) (U.powersetCard t : Set (Finset ℕ)) := by
    intro Q hQ
    obtain ⟨hQU, hQt⟩ := Finset.mem_powersetCard.mp (show Q ∈ U.powersetCard t from hQ)
    obtain ⟨A, hAS', hmin⟩ := S.exists_min_image (fun A => (T A \ Q).card) ⟨A₀, hAS⟩
    refine ⟨A, hAS', ?_⟩
    by_contra hne
    have h₁ : ¬ T A ⊆ Q := fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [ht A (hS hAS').1, hQt]))
    have h₂ : ¬ Q ⊆ T A := fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [ht A (hS hAS').1, hQt])).symm
    simp only [Finset.subset_iff, not_forall] at h₁ h₂
    obtain ⟨x, hxT, hxQ⟩ := h₁
    obtain ⟨y, hyQ, hyT⟩ := h₂
    have hyA : y ∈ A := (Finset.mem_union.mp ((hS hAS').2 ▸ hQU hyQ)).resolve_right hyT
    have hR := hD A (hS hAS').1 ((T A).erase x) (Finset.erase_subset x (T A))
    obtain ⟨B, hBF, e₁, e₂⟩ := local_swap T hu ht hd hx (hS hAS').1 hxT hyA (hfull _ hR)
    have hBS : B ∈ S := Finset.mem_filter.mpr ⟨hBF, e₂.trans (hS hAS').2⟩
    have hsm : T B \ Q = (T A \ Q).erase x := by
      rw [e₁]
      ext z
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hz : z = y
      · subst z; simp [hyQ]
      · simp [hz, and_assoc]
    have hlt := Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxQ⟩)
    exact (not_lt_of_ge (hmin B hBS)) (hsm.symm ▸ hlt)
  have hcard := Finset.card_le_card_of_surjOn T hsurj
  rw [Finset.card_powersetCard, hU, ← Nat.choose_symm_add, ← hf] at hcard
  have heS : S = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) hcard
  rw [← hU]
  apply Finset.card_le_card
  apply Finset.sup_le
  intro A hA
  have hh := (hS (show A ∈ S from heS.symm ▸ hA)).2
  exact hh ▸ Finset.subset_union_left

/-- Strict binomial bound whenever the support is larger than the clique support. -/
theorem uniform_strict {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {F : Finset (Finset ℕ)} (hf : F.card = n.choose k)
    (hu : ∀ A ∈ F, A.card = k) (hl : n < (F.sup id).card) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  classical
  let t := n - k
  have hkt : k + t = n := Nat.add_sub_of_le hkn
  have hf' : F.card = (k + t).choose k := by rwa [hkt]
  have hne (A : Finset ℕ) (hA : A ∈ F) : A.Nonempty := Finset.card_pos.mp (by rwa [hu A hA])
  have hrep (A : Finset ℕ) : ∃ T : Finset ℕ, A ∈ F → T ∈ reps F ∧ avoid F T = A := by
    by_cases hA : A ∈ F
    · obtain ⟨T, hT, he⟩ := exists_rep (hne A hA) (subset_gen F hA)
      exact ⟨T, fun _ => ⟨hT, he⟩⟩
    · exact ⟨∅, fun h => (hA h).elim⟩
  choose T hT using hrep
  let D := reps F
  have hDcard : D.card = (gen F).card := reps_card_eq hne
  have hD (A : Finset ℕ) (hA : A ∈ F) (R : Finset ℕ) (hR : R ⊆ T A) : R ∈ D :=
    reps_down (hT A hA).1 hR
  have hd (A : Finset ℕ) (hA : A ∈ F) : Disjoint A (T A) := by
    have h := avoid_disjoint F (T A)
    rwa [(hT A hA).2] at h
  have hx (A : Finset ℕ) (hA : A ∈ F) (B : Finset ℕ) (hB : B ∈ F) (hAB : A ≠ B) :
      ¬ Disjoint A (T B) := by
    intro hh
    have h := (disjoint_iff_subset_avoid hA).mp hh
    rw [(hT B hB).2] at h
    exact hAB (Finset.eq_of_subset_of_card_le h (by rw [hu A hA, hu B hB]))
  have hwt (R : Finset ℕ) : faceWeight F T k R ≤ 1 :=
    faceWeight_le hu (fun _ h => Finset.le_sup (f := id) h)
      (fun A hA => (mem_reps_iff.mp (hT A hA).1).1) hd hx R
  have hW : (∑ A ∈ F, pairWeight k (T A).card) ≤ 1 := by
    simpa [faceWeight] using hwt ∅
  have hsum := sum_faceWeight T k hD
  have hcardDq : (∑ R ∈ D, faceWeight F T k R) ≤ (D.card : ℚ) := by
    simpa using (Finset.sum_le_sum (s := D) (g := fun _ => (1 : ℚ)) (fun R _ => hwt R))
  have hbase : (F.card : ℚ) * pairMass k t = ((∑ j ∈ Icc k n, n.choose j : ℕ) : ℚ) := by
    rw [hf', pairMass_at, hkt]
  by_contra! hbad
  have hbadq : (D.card : ℚ) ≤ ((∑ j ∈ Icc k n, n.choose j : ℕ) : ℚ) := by
    exact_mod_cast (hDcard ▸ hbad)
  have hle : (∑ A ∈ F, pairMass k (T A).card) ≤ (F.card : ℚ) * pairMass k t :=
    hsum ▸ (hcardDq.trans (hbadq.trans_eq hbase.symm))
  obtain ⟨hr, heq⟩ := pairMass_balance F hk hf' (fun A => (T A).card) hW hle
  have htot : (∑ R ∈ D, faceWeight F T k R) = (D.card : ℚ) :=
    le_antisymm hcardDq (hbadq.trans_eq (hsum.trans (heq.trans hbase)).symm)
  have hfull (R : Finset ℕ) (hR : R ∈ D) : faceWeight F T k R = 1 := by
    by_contra he
    have hlt := Finset.sum_lt_sum (s := D) (g := fun _ => (1 : ℚ))
      (fun R _ => hwt R) ⟨R, hR, lt_of_le_of_ne (hwt R) he⟩
    simp [htot] at hlt
  have hsmall := support_of_full_faces T hf' hu hr hd hx hD hfull
  omega

end OMA.Mo75585H2

theorem sol : OMA.R_mo_75585_R2.H2 := by
  intro n k hk hkn F hF hu hs _ _
  exact OMA.Mo75585H2.uniform_strict (by omega) (by omega) hF hu (by omega)
end _Rollup_H2

theorem OMA.solution : type_of% @OMA.S_mo_75585.main :=
  OMA.R_mo_75585_R2.main _Rollup_H1.sol _Rollup_H2.sol
