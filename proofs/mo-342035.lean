import OMAStatements.S_mo_342035

/-!
# Proof for MO 342035

1. Every finite group `G` has a generating `Finset` `S` with `2 ^ S.card ≤ Nat.card G`
   (hence `S.card ≤ Nat.log 2 (Nat.card G)`), obtained by greedily adding elements outside
   the current closure and noting by Lagrange's theorem that each strict inclusion at least
   doubles the subgroup size.
2. Given `f 1 = 1` and `f (x * s) = f x * f s` for all `x : G` and `s ∈ S`, the set
   `K = {y : G | ∀ x, f (x * y) = f x * f y}` is a subgroup containing `S`, hence `K = ⊤`.
-/

private lemma exists_small_gen_aux (G : Type*) [Group G] [Finite G] :
    ∀ m : ℕ, ∀ S : Finset G,
      Nat.card G - Nat.card (Subgroup.closure (S : Set G)) ≤ m →
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) →
      ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧
        2 ^ T.card ≤ Nat.card (Subgroup.closure (T : Set G))
  | 0, S, hm, hpow => by
    classical
    let K := Subgroup.closure (S : Set G)
    change Nat.card G - Nat.card K ≤ 0 at hm
    have hK_le : Nat.card G ≤ Nat.card K := by omega
    have hidx_mul : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
    have hK_pos : 0 < Nat.card K := Nat.card_pos
    have hG_pos : 0 < Nat.card G := Nat.card_pos
    have hidx_ne : K.index ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hidx_mul
      omega
    have hidx_le : K.index ≤ 1 := by
      nlinarith
    have hidx_one : K.index = 1 := by omega
    exact ⟨S, Subgroup.index_eq_one.mp hidx_one, hpow⟩
  | m + 1, S, hm, hpow => by
    classical
    let K := Subgroup.closure (S : Set G)
    by_cases htop : K = ⊤
    · exact ⟨S, htop, hpow⟩
    · have hex : ∃ g : G, g ∉ K := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨g, hg⟩ := hex
      have hgS : g ∉ S := fun hmem => hg (Subgroup.subset_closure hmem)
      let L := Subgroup.closure ((insert g S : Finset G) : Set G)
      have hKL : K ≤ L := Subgroup.closure_mono (by simp)
      let KL : Subgroup L := K.subgroupOf L
      have hKL_ne : KL ≠ ⊤ := by
        intro hEq
        have hgL : g ∈ L := Subgroup.subset_closure (by simp)
        have : (⟨g, hgL⟩ : L) ∈ KL := hEq ▸ Subgroup.mem_top _
        exact hg this
      have hL_pos : 0 < Nat.card L := Nat.card_pos
      have hidx_mul : KL.index * Nat.card KL = Nat.card L := Subgroup.index_mul_card KL
      have hidx_ne : KL.index ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hidx_mul
        omega
      have hidx_ne_one : KL.index ≠ 1 := fun h1 => hKL_ne (Subgroup.index_eq_one.mp h1)
      have hidx_ge2 : 2 ≤ KL.index := by omega
      let eKL : KL ≃ K :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hKL hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hcard_eq : Nat.card KL = Nat.card K := Nat.card_congr eKL
      have hKL_dbl : 2 * Nat.card K ≤ Nat.card L := by
        rw [← hcard_eq, ← hidx_mul]
        exact Nat.mul_le_mul_right _ hidx_ge2
      have hpow' : 2 ^ (insert g S).card ≤ Nat.card L := by
        rw [Finset.card_insert_of_notMem hgS, pow_succ']
        calc
          2 * 2 ^ S.card ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 hpow
          _ ≤ Nat.card L := hKL_dbl
      have hK_pos : 0 < Nat.card K := Nat.card_pos
      have hK_lt_L : Nat.card K < Nat.card L := by omega
      have hL_le_G : Nat.card L ≤ Nat.card G := by
        have hLidx_mul : L.index * Nat.card L = Nat.card G := Subgroup.index_mul_card L
        have hG_pos : 0 < Nat.card G := Nat.card_pos
        have hLidx_pos : 0 < L.index := by
          by_contra h0
          have h0' : L.index = 0 := by omega
          rw [h0', zero_mul] at hLidx_mul
          omega
        nlinarith
      change Nat.card G - Nat.card K ≤ m + 1 at hm
      have hm' : Nat.card G - Nat.card L ≤ m := by omega
      exact exists_small_gen_aux G m (insert g S) hm' hpow'

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  obtain ⟨S, hStop, hSpow⟩ :=
    exists_small_gen_aux G (Nat.card G) ∅ (Nat.sub_le _ _) (by simp)
  have hcard_top : Nat.card (Subgroup.closure (S : Set G)) = Nat.card G := by
    rw [hStop]
    exact Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  rw [hcard_top] at hSpow
  refine ⟨S, Nat.le_log_of_pow_le (by norm_num) hSpow, fun f => ?_⟩
  constructor
  · intro hf
    exact ⟨by simpa using (hf 1 1).symm, fun x s _ => hf x s⟩
  · rintro ⟨hf1, hfs⟩
    let K : Subgroup G :=
      { carrier := {y : G | ∀ x : G, f (x * y) = f x * f y}
        one_mem' := fun x => by simp [hf1]
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ x => by
          rw [← mul_assoc, hy₂ (x * y₁), hy₁ x, mul_assoc, hy₂ y₁]
        inv_mem' := fun {y} hy => by
          have hy_inv_self : f (y⁻¹) * f y = 1 := by
            rw [← hy y⁻¹, inv_mul_cancel, hf1]
          have hfinv : f (y⁻¹) = (f y)⁻¹ := eq_inv_of_mul_eq_one_left hy_inv_self
          intro x
          have hx := hy (x * y⁻¹)
          rw [inv_mul_cancel_right] at hx
          rw [hfinv]
          exact eq_mul_inv_of_mul_eq hx.symm }
    have hSK : (S : Set G) ⊆ K := fun s hs x => hfs x s hs
    have hKtop : K = ⊤ := top_unique (hStop ▸ (Subgroup.closure_le K).mpr hSK)
    intro x y
    have hy : y ∈ K := hKtop ▸ Subgroup.mem_top y
    exact hy x
