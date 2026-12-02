import OMAStatements.S_mo_265125

/-!
# Proof of MO 265125: Circulant lower bound on labeled `r`-regular graphs on `n + 1` vertices

On `ZMod (n + 1)`, consider the set `J = {1, 2, …, ⌊n/2⌋}` of half-jumps. Each `k ∈ J` satisfies
`k ≠ 0` and `(k : ZMod (n + 1)) ≠ -(k : ZMod (n + 1))`, and the pairs `{(k : ZMod (n + 1)), -(k : ZMod (n + 1))}`
for distinct `k ∈ J` are pairwise disjoint (and disjoint from the antipodal element `(n + 1) / 2`
when `n` is odd).

For every subset `S ⊆ J` of cardinality `r / 2`, define the circulant graph `G_S` on `ZMod (n + 1)`
with connection set `C(S) = {±k : k ∈ S}` when `r` is even, and `C(S) = {±k : k ∈ S} ∪ {(n + 1) / 2}`
when `r` is odd (and `n` is odd). Each `G_S` is a simple `r`-regular graph, and `S ↦ G_S` is
injective because `S` is recovered from the neighborhood of `0`. Hence
`(n / 2).choose (r / 2) ≤ Nat.card (RegularGraphs n r)` whenever `¬(r % 2 = 1 ∧ n % 2 = 0)`.
-/

namespace OMA.P_mo_265125

open OMA.S_mo_265125

private lemma cast_zmod_inj {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ZMod (n + 1)) = (b : ZMod (n + 1))) : a = b := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

private lemma half_jump_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (k : ZMod (n + 1)) ≠ 0 := by
  intro h
  have h0 := cast_zmod_inj (n := n) (a := k) (b := 0) (by omega) (by omega) h
  omega

private lemma half_jump_ne_neg {n a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2)
    (hb1 : 1 ≤ b) (hb2 : b ≤ n / 2) :
    (a : ZMod (n + 1)) ≠ -(b : ZMod (n + 1)) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod (n + 1)) = (0 : ZMod (n + 1)) := by
    push_cast
    rw [h]
    ring
  have h0 := cast_zmod_inj (n := n) (a := a + b) (b := 0) (by omega) (by omega) hsum
  omega

private lemma half_jump_ne_antipode {n k : ℕ} (hn : n % 2 = 1) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (k : ZMod (n + 1)) ≠ (((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
  intro h
  have heq := cast_zmod_inj (n := n) (by omega) (by omega) h
  omega

private lemma neg_half_jump_ne_antipode {n k : ℕ} (hn : n % 2 = 1) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    -(k : ZMod (n + 1)) ≠ (((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
  intro h
  have hsum : ((k + (n + 1) / 2 : ℕ) : ZMod (n + 1)) = (0 : ZMod (n + 1)) := by
    push_cast
    rw [← h]
    ring
  have h0 := cast_zmod_inj (n := n) (a := k + (n + 1) / 2) (b := 0) (by omega) (by omega) hsum
  omega

private lemma antipode_ne_zero {n : ℕ} (hn : n % 2 = 1) :
    (((n + 1) / 2 : ℕ) : ZMod (n + 1)) ≠ 0 := by
  intro h
  have h0 := cast_zmod_inj (n := n) (a := (n + 1) / 2) (b := 0) (by omega) (by omega) h
  omega

private lemma antipode_neg {n : ℕ} (hn : n % 2 = 1) :
    -(((n + 1) / 2 : ℕ) : ZMod (n + 1)) = (((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
  have hsum : (((n + 1) / 2 + (n + 1) / 2 : ℕ) : ZMod (n + 1)) = 0 := by
    have heq : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
    rw [heq]
    exact ZMod.natCast_self (n + 1)
  push_cast at hsum
  exact eq_neg_of_add_eq_zero_left hsum |>.symm

private def connSet (n r : ℕ) (S : Finset ℕ) : Finset (ZMod (n + 1)) :=
  let pos := S.image (fun k : ℕ => (k : ZMod (n + 1)))
  let neg := S.image (fun k : ℕ => -(k : ZMod (n + 1)))
  if r % 2 = 1 then insert (((n + 1) / 2 : ℕ) : ZMod (n + 1)) (pos ∪ neg) else pos ∪ neg

private lemma connSet_symm {n r : ℕ} (hn : r % 2 = 1 → n % 2 = 1) (S : Finset ℕ)
    {x : ZMod (n + 1)} (hx : x ∈ connSet n r S) : -x ∈ connSet n r S := by
  unfold connSet at hx ⊢
  split_ifs at hx ⊢ with hr
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · left; exact antipode_neg (hn hr)
    · right; right; exact ⟨k, hk, rfl⟩
    · right; left; exact ⟨k, hk, by simp⟩
  · simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · right; exact ⟨k, hk, rfl⟩
    · left; exact ⟨k, hk, by simp⟩

private lemma zero_not_mem_connSet {n r : ℕ} (hn : r % 2 = 1 → n % 2 = 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n / 2)) :
    (0 : ZMod (n + 1)) ∉ connSet n r S := by
  unfold connSet
  split_ifs with hr
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨(antipode_ne_zero (hn hr)).symm, ?_, ?_⟩
    · intro k hk
      have hkm := Finset.mem_Icc.mp (hS hk)
      exact half_jump_ne_zero hkm.1 hkm.2
    · intro k hk hneg
      have hkm := Finset.mem_Icc.mp (hS hk)
      exact half_jump_ne_zero hkm.1 hkm.2 (neg_eq_zero.mp hneg)
  · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · intro k hk
      have hkm := Finset.mem_Icc.mp (hS hk)
      exact half_jump_ne_zero hkm.1 hkm.2
    · intro k hk hneg
      have hkm := Finset.mem_Icc.mp (hS hk)
      exact half_jump_ne_zero hkm.1 hkm.2 (neg_eq_zero.mp hneg)

private lemma connSet_card {n r : ℕ} (hn : r % 2 = 1 → n % 2 = 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n / 2)) (hcard : S.card = r / 2) :
    (connSet n r S).card = r := by
  have hpos_card : (S.image (fun k : ℕ => (k : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ham := Finset.mem_Icc.mp (hS ha)
    have hbm := Finset.mem_Icc.mp (hS hb)
    exact cast_zmod_inj (by omega) (by omega) hab
  have hneg_card : (S.image (fun k : ℕ => -(k : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ham := Finset.mem_Icc.mp (hS ha)
    have hbm := Finset.mem_Icc.mp (hS hb)
    exact cast_zmod_inj (by omega) (by omega) (neg_inj.mp hab)
  have hdisj : Disjoint (S.image (fun k : ℕ => (k : ZMod (n + 1))))
      (S.image (fun k : ℕ => -(k : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
    have ham := Finset.mem_Icc.mp (hS ha)
    have hbm := Finset.mem_Icc.mp (hS hb)
    exact half_jump_ne_neg ham.1 ham.2 hbm.1 hbm.2 hab.symm
  have hunion : (S.image (fun k : ℕ => (k : ZMod (n + 1))) ∪
      S.image (fun k : ℕ => -(k : ZMod (n + 1)))).card = 2 * (r / 2) := by
    rw [Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card, hcard]
    omega
  unfold connSet
  split_ifs with hr
  · have hnot : (((n + 1) / 2 : ℕ) : ZMod (n + 1)) ∉
        (S.image (fun k : ℕ => (k : ZMod (n + 1))) ∪ S.image (fun k : ℕ => -(k : ZMod (n + 1)))) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨?_, ?_⟩
      · intro k hk
        have hkm := Finset.mem_Icc.mp (hS hk)
        exact half_jump_ne_antipode (hn hr) hkm.1 hkm.2
      · intro k hk
        have hkm := Finset.mem_Icc.mp (hS hk)
        exact neg_half_jump_ne_antipode (hn hr) hkm.1 hkm.2
    rw [Finset.card_insert_of_notMem hnot, hunion]
    omega
  · rw [hunion]
    omega

private def circGraph (n r : ℕ) (hn : r % 2 = 1 → n % 2 = 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2)) : SimpleGraph (ZMod (n + 1)) where
  Adj u v := (v - u) ∈ connSet n r S
  symm := ⟨fun u v huv => by
    have h := connSet_symm hn S huv
    simpa [neg_sub] using h⟩
  loopless := ⟨fun u hu => by
    rw [sub_self] at hu
    exact zero_not_mem_connSet hn hS hu⟩

private lemma circGraph_regular {n r : ℕ} (hn : r % 2 = 1 → n % 2 = 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n / 2)) (hcard : S.card = r / 2)
    (v : ZMod (n + 1)) : ((circGraph n r hn S hS).neighborSet v).ncard = r := by
  have hset : (circGraph n r hn S hS).neighborSet v =
      (((connSet n r S).image (fun d => v + d) : Finset (ZMod (n + 1))) : Set (ZMod (n + 1))) := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, circGraph, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro h
      exact ⟨u - v, h, by abel⟩
    · rintro ⟨d, hd, rfl⟩
      rw [add_sub_cancel_left]
      exact hd
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective v)]
  exact connSet_card hn hS hcard

private lemma mem_S_iff_mem_connSet {n r : ℕ} (hn : r % 2 = 1 → n % 2 = 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n / 2)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (n / 2)) :
    k ∈ S ↔ (k : ZMod (n + 1)) ∈ connSet n r S := by
  have hkm := Finset.mem_Icc.mp hk
  constructor
  · intro hkS
    unfold connSet
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkS))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkS)
  · intro hmem
    unfold connSet at hmem
    split_ifs at hmem with hr
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with hanti | ⟨a, ha, hka⟩ | ⟨a, ha, hka⟩
      · exact absurd hanti (half_jump_ne_antipode (hn hr) hkm.1 hkm.2)
      · have ham := Finset.mem_Icc.mp (hS ha)
        have : a = k := cast_zmod_inj (by omega) (by omega) hka
        rwa [← this]
      · have ham := Finset.mem_Icc.mp (hS ha)
        exact absurd hka.symm (half_jump_ne_neg hkm.1 hkm.2 ham.1 ham.2)
    · simp only [Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with ⟨a, ha, hka⟩ | ⟨a, ha, hka⟩
      · have ham := Finset.mem_Icc.mp (hS ha)
        have : a = k := cast_zmod_inj (by omega) (by omega) hka
        rwa [← this]
      · have ham := Finset.mem_Icc.mp (hS ha)
        exact absurd hka.symm (half_jump_ne_neg hkm.1 hkm.2 ham.1 ham.2)

end OMA.P_mo_265125

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  split_ifs with hbad
  · exact Nat.zero_le _
  · have hn : r % 2 = 1 → n % 2 = 1 := by omega
    let dom := (Finset.Icc 1 (n / 2)).powersetCard (r / 2)
    let f : {S : Finset ℕ // S ∈ dom} → OMA.S_mo_265125.RegularGraphs n r := fun S =>
      have hS := Finset.mem_powersetCard.mp S.property
      ⟨OMA.P_mo_265125.circGraph n r hn S.val hS.1,
       OMA.P_mo_265125.circGraph_regular hn hS.1 hS.2⟩
    have hinj : Function.Injective f := by
      intro S₁ S₂ hEq
      have hS₁ := Finset.mem_powersetCard.mp S₁.property
      have hS₂ := Finset.mem_powersetCard.mp S₂.property
      apply Subtype.ext
      ext k
      by_cases hk : k ∈ Finset.Icc 1 (n / 2)
      · rw [OMA.P_mo_265125.mem_S_iff_mem_connSet hn hS₁.1 hk,
            OMA.P_mo_265125.mem_S_iff_mem_connSet hn hS₂.1 hk]
        have hadj : (f S₁).val.Adj 0 (k : ZMod (n + 1)) ↔ (f S₂).val.Adj 0 (k : ZMod (n + 1)) := by
          rw [hEq]
        simpa [f, OMA.P_mo_265125.circGraph] using hadj
      · constructor <;> intro hmem
        · exact absurd (hS₁.1 hmem) hk
        · exact absurd (hS₂.1 hmem) hk
    have : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
      unfold OMA.S_mo_265125.RegularGraphs
      infer_instance
    have hle := Nat.card_le_card_of_injective f hinj
    have hdom : Nat.card {S : Finset ℕ // S ∈ dom} = (n / 2).choose (r / 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      simp [dom, Finset.card_powersetCard, Nat.card_Icc]
    omega
