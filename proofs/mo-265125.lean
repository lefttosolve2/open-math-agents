import OMAStatements.S_mo_265125
import Mathlib

/-!
# Proof of `OMA.S_mo_265125.main`

For any `n, r : ℕ`, if `r % 2 = 1 ∧ n % 2 = 0` or `n / 2 < r / 2`, the lower bound is `0`.
Otherwise `r / 2 ≤ n / 2` and either `r` is even or `n` is odd (so `n + 1` is even).
Every `(r / 2)`-element subset `S ⊆ {1, ..., n / 2}` determines a symmetric, loopless circulant
jump set `J S ⊆ ZMod (n + 1)` of size `r` (consisting of `±k` for `k ∈ S`, together with the
antipodal jump `(n + 1) / 2` when `r` is odd). The map `S ↦ Cayley(ZMod (n + 1), J S)` is an
injection from `{1, ..., n / 2}.powersetCard (r / 2)` into `RegularGraphs n r`, yielding
`(n / 2).choose (r / 2) ≤ Nat.card (RegularGraphs n r)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  by_cases hpar : r % 2 = 1 ∧ n % 2 = 0
  · simp [hpar]
  rw [if_neg hpar]
  by_cases hlt : n / 2 < r / 2
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _
  have hrle : r / 2 ≤ n / 2 := le_of_not_gt hlt
  have hvalid : r % 2 = 0 ∨ n % 2 = 1 := by omega
  let posJumps : Finset ℕ := Finset.Icc 1 (n / 2)
  have hcast_ne0 : ∀ k ∈ posJumps, (k : ZMod (n + 1)) ≠ 0 := by
    intro k hk h0
    rw [Finset.mem_Icc] at hk
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : k < n + 1), ZMod.val_zero] at hv
    omega
  have hcast_inj : ∀ k₁ ∈ posJumps, ∀ k₂ ∈ posJumps,
      (k₁ : ZMod (n + 1)) = (k₂ : ZMod (n + 1)) → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega : k₁ < n + 1),
      ZMod.val_natCast_of_lt (by omega : k₂ < n + 1)] at hv
    exact hv
  have hcast_ne_neg : ∀ k₁ ∈ posJumps, ∀ k₂ ∈ posJumps,
      (k₁ : ZMod (n + 1)) ≠ -(k₂ : ZMod (n + 1)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    have h0 : ((k₁ + k₂ : ℕ) : ZMod (n + 1)) = 0 := by
      push_cast
      rw [heq, neg_add_cancel]
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : k₁ + k₂ < n + 1), ZMod.val_zero] at hv
    omega
  let m : ℕ := (n + 1) / 2
  have hm_ne0 : n % 2 = 1 → (m : ZMod (n + 1)) ≠ 0 := by
    intro hn h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : m < n + 1), ZMod.val_zero] at hv
    omega
  have hm_neg : n % 2 = 1 → -(m : ZMod (n + 1)) = (m : ZMod (n + 1)) := by
    intro hn
    rw [neg_eq_iff_add_eq_zero]
    have h2m : m + m = n + 1 := by omega
    have hsum : ((m : ZMod (n + 1)) + (m : ZMod (n + 1))) = ((n + 1 : ℕ) : ZMod (n + 1)) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (n + 1)) h2m
    rw [hsum, ZMod.natCast_self]
  have hm_ne_pos : n % 2 = 1 → ∀ k ∈ posJumps, (m : ZMod (n + 1)) ≠ (k : ZMod (n + 1)) := by
    intro hn k hk heq
    rw [Finset.mem_Icc] at hk
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega : m < n + 1),
      ZMod.val_natCast_of_lt (by omega : k < n + 1)] at hv
    omega
  have hm_ne_neg : n % 2 = 1 → ∀ k ∈ posJumps, (m : ZMod (n + 1)) ≠ -(k : ZMod (n + 1)) := by
    intro hn k hk heq
    rw [Finset.mem_Icc] at hk
    have h0 : ((m + k : ℕ) : ZMod (n + 1)) = 0 := by
      push_cast
      rw [heq, neg_add_cancel]
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : m + k < n + 1), ZMod.val_zero] at hv
    omega
  let J₀ : Finset ℕ → Finset (ZMod (n + 1)) :=
    fun S => S.image (Nat.cast : ℕ → ZMod (n + 1)) ∪ S.image (fun k : ℕ => -(k : ZMod (n + 1)))
  let J : Finset ℕ → Finset (ZMod (n + 1)) :=
    fun S => if r % 2 = 0 then J₀ S else insert (m : ZMod (n + 1)) (J₀ S)
  have hJ_zero : ∀ S, S ⊆ posJumps → (0 : ZMod (n + 1)) ∉ J S := by
    intro S hS hmem
    by_cases hr0 : r % 2 = 0
    · simp only [J, hr0, ↓reduceIte, J₀, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with ⟨k, hk, hk0⟩ | ⟨k, hk, hk0⟩
      · exact hcast_ne0 k (hS hk) hk0
      · exact hcast_ne0 k (hS hk) (neg_eq_zero.mp hk0)
    · have hn : n % 2 = 1 := by omega
      simp only [J, hr0, ↓reduceIte, Finset.mem_insert, J₀, Finset.mem_union,
        Finset.mem_image] at hmem
      rcases hmem with hm0 | ⟨k, hk, hk0⟩ | ⟨k, hk, hk0⟩
      · exact hm_ne0 hn hm0.symm
      · exact hcast_ne0 k (hS hk) hk0
      · exact hcast_ne0 k (hS hk) (neg_eq_zero.mp hk0)
  have hJ_sym : ∀ S, ∀ d : ZMod (n + 1), d ∈ J S → -d ∈ J S := by
    intro S d hd
    by_cases hr0 : r % 2 = 0
    · simp only [J, hr0, ↓reduceIte, J₀, Finset.mem_union, Finset.mem_image] at hd ⊢
      rcases hd with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
      · exact Or.inl ⟨k, hk, (neg_neg _).symm⟩
    · have hn : n % 2 = 1 := by omega
      simp only [J, hr0, ↓reduceIte, Finset.mem_insert, J₀, Finset.mem_union,
        Finset.mem_image] at hd ⊢
      rcases hd with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact Or.inl (hm_neg hn)
      · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
      · exact Or.inr (Or.inl ⟨k, hk, (neg_neg _).symm⟩)
  have hJ_card : ∀ S, S ⊆ posJumps → S.card = r / 2 → (J S).card = r := by
    intro S hS hSc
    have hdisj : Disjoint (S.image (Nat.cast : ℕ → ZMod (n + 1)))
        (S.image (fun k : ℕ => -(k : ZMod (n + 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨k₁, hk₁, rfl⟩
      rcases hx2 with ⟨k₂, hk₂, h2⟩
      exact hcast_ne_neg k₁ (hS hk₁) k₂ (hS hk₂) h2.symm
    have hc1 : (S.image (Nat.cast : ℕ → ZMod (n + 1))).card = S.card :=
      Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq =>
        hcast_inj k₁ (hS hk₁) k₂ (hS hk₂) heq
    have hc2 : (S.image (fun k : ℕ => -(k : ZMod (n + 1)))).card = S.card :=
      Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq =>
        hcast_inj k₁ (hS hk₁) k₂ (hS hk₂) (neg_inj.mp heq)
    have hcJ0 : (J₀ S).card = 2 * (r / 2) := by
      dsimp [J₀]
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, hSc, two_mul]
    by_cases hr0 : r % 2 = 0
    · simp only [J, hr0, ↓reduceIte]
      omega
    · have hn : n % 2 = 1 := by omega
      have hm_notin : (m : ZMod (n + 1)) ∉ J₀ S := by
        simp only [J₀, Finset.mem_union, Finset.mem_image]
        rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
        · exact hm_ne_pos hn k (hS hk) heq.symm
        · exact hm_ne_neg hn k (hS hk) heq.symm
      simp only [J, hr0, ↓reduceIte, Finset.card_insert_of_notMem hm_notin]
      omega
  have hJ_mem_pos : ∀ S, S ⊆ posJumps → ∀ k ∈ posJumps,
      ((k : ZMod (n + 1)) ∈ J S ↔ k ∈ S) := by
    intro S hS k hk
    constructor
    · intro hmem
      by_cases hr0 : r % 2 = 0
      · simp only [J, hr0, ↓reduceIte, J₀, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨k', hk', heq⟩ | ⟨k', hk', heq⟩
        · rwa [hcast_inj k' (hS hk') k hk heq] at hk'
        · exact absurd heq.symm (hcast_ne_neg k hk k' (hS hk'))
      · have hn : n % 2 = 1 := by omega
        simp only [J, hr0, ↓reduceIte, Finset.mem_insert, J₀, Finset.mem_union,
          Finset.mem_image] at hmem
        rcases hmem with heq | ⟨k', hk', heq⟩ | ⟨k', hk', heq⟩
        · exact absurd heq.symm (hm_ne_pos hn k hk)
        · rwa [hcast_inj k' (hS hk') k hk heq] at hk'
        · exact absurd heq.symm (hcast_ne_neg k hk k' (hS hk'))
    · intro hkS
      have hJ0 : (k : ZMod (n + 1)) ∈ J₀ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkS)
      by_cases hr0 : r % 2 = 0
      · simp [J, hr0, hJ0]
      · simp [J, hr0, hJ0]
  let mkG : ∀ S : Finset ℕ, S ⊆ posJumps → SimpleGraph (ZMod (n + 1)) :=
    fun S hS =>
      { Adj := fun u v => v - u ∈ J S
        symm := ⟨fun {u v} huv => by simpa [neg_sub] using hJ_sym S (v - u) huv⟩
        loopless := ⟨fun {u} hu => hJ_zero S hS (by simpa [sub_self] using hu)⟩ }
  have hdeg : ∀ (S : Finset ℕ) (hS : S ⊆ posJumps) (hSc : S.card = r / 2)
      (v : ZMod (n + 1)), ((mkG S hS).neighborSet v).ncard = r := by
    intro S hS hSc v
    have hset : (mkG S hS).neighborSet v =
        (fun d : ZMod (n + 1) => v + d) '' (J S : Set (ZMod (n + 1))) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, mkG, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hw
        exact ⟨w - v, hw, add_sub_cancel v w⟩
      · rintro ⟨d, hd, rfl⟩
        simpa [add_sub_cancel_left] using hd
    rw [hset, Set.ncard_image_of_injective _ (add_right_injective v),
      Set.ncard_coe_finset, hJ_card S hS hSc]
  let f : {S : Finset ℕ // S ∈ posJumps.powersetCard (r / 2)} →
      OMA.S_mo_265125.RegularGraphs n r :=
    fun ⟨S, hS⟩ =>
      ⟨mkG S (Finset.mem_powersetCard.mp hS).1,
        hdeg S (Finset.mem_powersetCard.mp hS).1 (Finset.mem_powersetCard.mp hS).2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hfeq
    have hGeq : mkG S₁ (Finset.mem_powersetCard.mp hS₁).1 =
        mkG S₂ (Finset.mem_powersetCard.mp hS₂).1 :=
      congrArg Subtype.val hfeq
    apply Subtype.ext
    ext k
    by_cases hk : k ∈ posJumps
    · have h1 := (hJ_mem_pos S₁ (Finset.mem_powersetCard.mp hS₁).1 k hk).symm
      have h2 := (hJ_mem_pos S₂ (Finset.mem_powersetCard.mp hS₂).1 k hk).symm
      have hadj : (mkG S₁ (Finset.mem_powersetCard.mp hS₁).1).Adj 0 (k : ZMod (n + 1)) ↔
          (mkG S₂ (Finset.mem_powersetCard.mp hS₂).1).Adj 0 (k : ZMod (n + 1)) := by
        rw [hGeq]
      simp only [mkG, sub_zero] at hadj
      exact h1.trans (hadj.trans h2.symm)
    · have hk1 : k ∉ S₁ := fun h => hk ((Finset.mem_powersetCard.mp hS₁).1 h)
      have hk2 : k ∉ S₂ := fun h => hk ((Finset.mem_powersetCard.mp hS₂).1 h)
      simp [hk1, hk2]
  have hfinR : Finite (OMA.S_mo_265125.RegularGraphs n r) :=
    Finite.of_injective (fun G : OMA.S_mo_265125.RegularGraphs n r => G.1.Adj) fun G₁ G₂ h => by
      apply Subtype.ext
      ext u v
      exact iff_of_eq (congrFun (congrFun h u) v)
  letI : Fintype (OMA.S_mo_265125.RegularGraphs n r) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Finset.card_powersetCard, ← Nat.card_eq_fintype_card] at hle
  simpa [posJumps] using hle
