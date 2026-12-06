import OMAStatements.S_mo_130667

namespace Mo130667

structure Heis3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

lemma Heis3.ext {x y : Heis3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

def heisMul (x y : Heis3) : Heis3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
def heisOne : Heis3 := ⟨0, 0, 0⟩
def heisInv (x : Heis3) : Heis3 := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

lemma heisMul_assoc (x y z : Heis3) : heisMul (heisMul x y) z = heisMul x (heisMul y z) := by
  apply Heis3.ext <;> dsimp [heisMul] <;> ring
lemma heisOne_mul (x : Heis3) : heisMul heisOne x = x := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
lemma heisMul_one (x : Heis3) : heisMul x heisOne = x := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
lemma heisInv_mul (x : Heis3) : heisMul (heisInv x) x = heisOne := by
  apply Heis3.ext <;> dsimp [heisMul, heisOne, heisInv] <;> ring

instance : Group Heis3 where
  mul := heisMul
  one := heisOne
  inv := heisInv
  mul_assoc := heisMul_assoc
  one_mul := heisOne_mul
  mul_one := heisMul_one
  inv_mul_cancel := heisInv_mul

@[simp] lemma Heis3.mul_a (x y : Heis3) : (x * y).a = x.a + y.a := rfl
@[simp] lemma Heis3.mul_b (x y : Heis3) : (x * y).b = x.b + y.b := rfl
@[simp] lemma Heis3.mul_c (x y : Heis3) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma Heis3.one_a : (1 : Heis3).a = 0 := rfl
@[simp] lemma Heis3.one_b : (1 : Heis3).b = 0 := rfl
@[simp] lemma Heis3.one_c : (1 : Heis3).c = 0 := rfl
@[simp] lemma Heis3.inv_a (x : Heis3) : x⁻¹.a = -x.a := rfl
@[simp] lemma Heis3.inv_b (x : Heis3) : x⁻¹.b = -x.b := rfl
@[simp] lemma Heis3.inv_c (x : Heis3) : x⁻¹.c = -x.c + x.a * x.b := rfl

lemma Heis3.card_eq : Nat.card Heis3 = 3 ^ (2 * 1 + 1) := by
  let e : Heis3 ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    { toFun := fun x => (x.a, x.b, x.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  norm_num

lemma mem_center_iff (z : Heis3) : z ∈ Subgroup.center Heis3 ↔ z.a = 0 ∧ z.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz
    have h1 := congrArg Heis3.c (hz ⟨1, 0, 0⟩)
    have h2 := congrArg Heis3.c (hz ⟨0, 1, 0⟩)
    simp only [Heis3.mul_c] at h1 h2
    have hb : z.b = 0 := by linear_combination h1
    have ha : z.a = 0 := by linear_combination -h2
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩ g
    apply Heis3.ext <;> simp [ha, hb, add_comm]

lemma card_center_eq : Nat.card (Subgroup.center Heis3) = 3 := by
  let e : Subgroup.center Heis3 ≃ ZMod 3 :=
    { toFun := fun z => z.1.c
      invFun := fun c => ⟨⟨0, 0, c⟩, (mem_center_iff _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ => by
        obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
        ext1
        exact Heis3.ext ha.symm hb.symm rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

lemma commutator_eq_center : commutator Heis3 = Subgroup.center Heis3 := by
  apply le_antisymm
  · rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [mem_center_iff, commutatorElement_def]
    simp only [Heis3.mul_a, Heis3.mul_b, Heis3.inv_a, Heis3.inv_b]
    constructor <;> ring
  · intro z hz
    obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
    have hcomm : ⁅(⟨1, 0, 0⟩ : Heis3), ⟨0, 1, 0⟩⁆ = ⟨0, 0, 1⟩ := by
      rw [commutatorElement_def]
      apply Heis3.ext <;> simp
    have h1 : (⟨0, 0, 1⟩ : Heis3) ∈ commutator Heis3 := by
      rw [← hcomm, commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h2 : (⟨0, 0, 2⟩ : Heis3) ∈ commutator Heis3 := by
      have hmul : (⟨0, 0, 1⟩ : Heis3) * ⟨0, 0, 1⟩ = ⟨0, 0, 2⟩ := by
        apply Heis3.ext <;> simp; decide
      rw [← hmul]
      exact Subgroup.mul_mem _ h1 h1
    rcases z with ⟨za, zb, zc⟩
    dsimp at ha hb
    subst ha hb
    fin_cases zc
    · exact Subgroup.one_mem _
    · exact h1
    · exact h2

lemma frattini_eq_center : frattini Heis3 = Subgroup.center Heis3 := by
  apply le_antisymm
  · let H1 : Subgroup Heis3 :=
      { carrier := {g | g.b = 0}
        mul_mem' := fun {x y} hx hy => by simp [Set.mem_setOf_eq] at hx hy ⊢; simp [hx, hy]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by simp [Set.mem_setOf_eq] at hx ⊢; simp [hx] }
    let H2 : Subgroup Heis3 :=
      { carrier := {g | g.a = 0}
        mul_mem' := fun {x y} hx hy => by simp [Set.mem_setOf_eq] at hx hy ⊢; simp [hx, hy]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by simp [Set.mem_setOf_eq] at hx ⊢; simp [hx] }
    have hH1 : IsCoatom H1 := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · have : (⟨0, 1, 0⟩ : Heis3) ∈ H1 := h.symm ▸ Subgroup.mem_top _
        exact absurd this (by decide)
      · rw [eq_top_iff]
        intro g _
        obtain ⟨k, hkK, hkH1⟩ := SetLike.exists_of_lt hK
        have hmem_kb : (⟨0, k.b, 0⟩ : Heis3) ∈ K := by
          have hdecomp : (⟨k.a, 0, k.c - k.a * k.b⟩ : Heis3) * ⟨0, k.b, 0⟩ = k := by
            apply Heis3.ext <;> simp <;> ring
          have hin : (⟨k.a, 0, k.c - k.a * k.b⟩ : Heis3) ∈ K := hK.le (show _ = 0 from rfl)
          have := K.mul_mem (K.inv_mem hin) hkK
          rwa [← hdecomp, inv_mul_cancel_left] at this
        have hmem_1 : (⟨0, 1, 0⟩ : Heis3) ∈ K := by
          have hkbc : k.b = 1 ∨ k.b = 2 := by
            have hkb : k.b ≠ 0 := hkH1
            have := k.b
            fin_cases this <;> simp_all
          rcases hkbc with h | h
          · simpa [h] using hmem_kb
          · have hsq : (⟨0, 2, 0⟩ : Heis3) * ⟨0, 2, 0⟩ = ⟨0, 1, 0⟩ := by
              apply Heis3.ext <;> simp <;> decide
            rw [← hsq]
            rw [h] at hmem_kb
            exact K.mul_mem hmem_kb hmem_kb
        have hmem_2 : (⟨0, 2, 0⟩ : Heis3) ∈ K := by
          have hsq : (⟨0, 1, 0⟩ : Heis3) * ⟨0, 1, 0⟩ = ⟨0, 2, 0⟩ := by
            apply Heis3.ext <;> simp <;> decide
          rw [← hsq]
          exact K.mul_mem hmem_1 hmem_1
        have hg_decomp : g = ⟨g.a, 0, g.c - g.a * g.b⟩ * ⟨0, g.b, 0⟩ := by
          apply Heis3.ext <;> simp <;> ring
        rw [hg_decomp]
        refine K.mul_mem (hK.le (show _ = 0 from rfl)) ?_
        have hgb := g.b
        fin_cases hgb
        · exact K.one_mem
        · exact hmem_1
        · exact hmem_2
    have hH2 : IsCoatom H2 := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · have : (⟨1, 0, 0⟩ : Heis3) ∈ H2 := h.symm ▸ Subgroup.mem_top _
        exact absurd this (by decide)
      · rw [eq_top_iff]
        intro g _
        obtain ⟨k, hkK, hkH2⟩ := SetLike.exists_of_lt hK
        have hmem_ka : (⟨k.a, 0, 0⟩ : Heis3) ∈ K := by
          have hdecomp : (⟨k.a, 0, 0⟩ : Heis3) * ⟨0, k.b, k.c⟩ = k := by
            apply Heis3.ext <;> simp
          have hin : (⟨0, k.b, k.c⟩ : Heis3) ∈ K := hK.le (show _ = 0 from rfl)
          have := K.mul_mem hkK (K.inv_mem hin)
          rwa [← hdecomp, mul_inv_cancel_right] at this
        have hmem_1 : (⟨1, 0, 0⟩ : Heis3) ∈ K := by
          have hkac : k.a = 1 ∨ k.a = 2 := by
            have hka : k.a ≠ 0 := hkH2
            have := k.a
            fin_cases this <;> simp_all
          rcases hkac with h | h
          · simpa [h] using hmem_ka
          · have hsq : (⟨2, 0, 0⟩ : Heis3) * ⟨2, 0, 0⟩ = ⟨1, 0, 0⟩ := by
              apply Heis3.ext <;> simp <;> decide
            rw [← hsq]
            rw [h] at hmem_ka
            exact K.mul_mem hmem_ka hmem_ka
        have hmem_2 : (⟨2, 0, 0⟩ : Heis3) ∈ K := by
          have hsq : (⟨1, 0, 0⟩ : Heis3) * ⟨1, 0, 0⟩ = ⟨2, 0, 0⟩ := by
            apply Heis3.ext <;> simp <;> decide
          rw [← hsq]
          exact K.mul_mem hmem_1 hmem_1
        have hg_decomp : g = ⟨g.a, 0, 0⟩ * ⟨0, g.b, g.c⟩ := by
          apply Heis3.ext <;> simp
        rw [hg_decomp]
        refine K.mul_mem ?_ (hK.le (show _ = 0 from rfl))
        have hga := g.a
        fin_cases hga
        · exact K.one_mem
        · exact hmem_1
        · exact hmem_2
    intro g hg
    rw [mem_center_iff]
    exact ⟨frattini_le_coatom hH2 hg, frattini_le_coatom hH1 hg⟩
  · rw [frattini, Order.radical, le_iInf₂_iff]
    intro M hM
    by_contra hnot
    have hlt : M < M ⊔ Subgroup.center Heis3 := lt_sup_of_not_le_right hnot
    have htop : M ⊔ Subgroup.center Heis3 = ⊤ := hM.2 _ hlt
    have hnorm_sup : M ⊔ Subgroup.center Heis3 ≤ M.normalizer := by
      refine sup_le Subgroup.le_normalizer ?_
      intro z hz
      rw [Subgroup.mem_normalizer_iff]
      intro m
      rw [Subgroup.mem_center_iff.mp hz m, mul_inv_cancel_right]
    have hnorm : M.Normal := Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (htop ▸ hnorm_sup))
    let q := QuotientGroup.mk' M
    have hq_surj : Subgroup.map q (Subgroup.center Heis3) = ⊤ := by
      have h1 : Subgroup.map q (M ⊔ Subgroup.center Heis3) = ⊤ := by
        rw [htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
      rw [Subgroup.map_sup] at h1
      have hMbot : Subgroup.map q M = ⊥ := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_bot, q]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact (QuotientGroup.eq_one_iff m).mpr hm
        · intro hx
          exact ⟨1, M.one_mem, hx.symm⟩
      rwa [hMbot, bot_sup_eq] at h1
    have hcomm_le : commutator Heis3 ≤ M := by
      rw [commutator, Subgroup.commutator_le]
      intro x _ y _
      have hx : q x ∈ Subgroup.map q (Subgroup.center Heis3) := hq_surj ▸ Subgroup.mem_top _
      have hy : q y ∈ Subgroup.map q (Subgroup.center Heis3) := hq_surj ▸ Subgroup.mem_top _
      obtain ⟨z1, hz1, hqz1⟩ := hx
      obtain ⟨z2, hz2, hqz2⟩ := hy
      rw [← QuotientGroup.eq_one_iff (M := M)]
      change q ⁅x, y⁆ = 1
      have hcomm_eq : q ⁅x, y⁆ = ⁅q x, q y⁆ := map_commutatorElement q x y
      rw [hcomm_eq, ← hqz1, ← hqz2, ← map_commutatorElement q z1 z2]
      have hzcomm : ⁅z1, z2⁆ = 1 := by
        rw [commutatorElement_def, Subgroup.mem_center_iff.mp hz1 z2, mul_inv_cancel, one_mul,
          mul_inv_cancel]
      rw [hzcomm, map_one]
    exact hnot (commutator_eq_center ▸ hcomm_le)

lemma pow_two_mod_three (n m : ℕ) (h : n % 3 = m % 3) : (2 : ZMod 7) ^ n = (2 : ZMod 7) ^ m := by
  have hpow : ∀ k : ℕ, (2 : ZMod 7) ^ k = (2 : ZMod 7) ^ (k % 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul]
    have h8 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [h8, one_pow, one_mul]
  rw [hpow n, hpow m, h]

def blockA (g : Heis3) : Matrix (ZMod 3) (ZMod 3) (ZMod 7) :=
  Matrix.of fun i j => if i + g.a = j then (2 : ZMod 7) ^ (g.c.val + g.b.val * i.val) else 0

lemma blockA_one : blockA (1 : Heis3) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  dsimp [blockA]
  simp only [Heis3.one_a, Heis3.one_b, Heis3.one_c, add_zero, ZMod.val_zero, zero_mul]
  split_ifs <;> simp

lemma blockA_mul (x y : Heis3) : blockA (x * y) = blockA x * blockA y := by
  ext i k
  dsimp [blockA, Matrix.mul_apply]
  have hsum : (∑ j : ZMod 3,
      (if i + x.a = j then (2 : ZMod 7) ^ (x.c.val + x.b.val * i.val) else 0) *
      (if j + y.a = k then (2 : ZMod 7) ^ (y.c.val + y.b.val * j.val) else 0)) =
      if i + (x.a + y.a) = k then
        (2 : ZMod 7) ^ (x.c.val + x.b.val * i.val) *
        (2 : ZMod 7) ^ (y.c.val + y.b.val * (i + x.a).val)
      else 0 := by
    rw [Finset.sum_eq_single (i + x.a)]
    · simp only [↓reduceIte]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; linear_combination h1
      · exfalso; apply h1; linear_combination h2
      · rfl
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  simp only [Heis3.mul_a, Heis3.mul_b, Heis3.mul_c]
  split_ifs with h
  · rw [← pow_add]
    apply pow_two_mod_three
    have hc : (x.c + y.c + x.a * y.b).val % 3 = (x.c.val + y.c.val + x.a.val * y.b.val) % 3 := by
      rw [ZMod.val_add, ZMod.val_add, ZMod.val_mul]
      omega
    have hb : (x.b + y.b).val % 3 = (x.b.val + y.b.val) % 3 := by
      rw [ZMod.val_add]
      omega
    have hi : (i + x.a).val % 3 = (i.val + x.a.val) % 3 := by
      rw [ZMod.val_add]
      omega
    have hleft : ((x.c + y.c + x.a * y.b).val + (x.b + y.b).val * i.val) % 3 =
        (x.c.val + y.c.val + x.a.val * y.b.val + (x.b.val + y.b.val) * i.val) % 3 := by
      rw [Nat.add_mod, hc, Nat.mul_mod, hb, ← Nat.mul_mod, ← Nat.add_mod]
    have hright : (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * (i + x.a).val)) % 3 =
        (x.c.val + x.b.val * i.val + (y.c.val + y.b.val * (i.val + x.a.val))) % 3 := by
      rw [Nat.add_mod (x.c.val + _), Nat.add_mod y.c.val, Nat.mul_mod y.b.val, hi,
        ← Nat.mul_mod, ← Nat.add_mod, ← Nat.add_mod]
    rw [hleft, hright]
    ring_nf
  · rfl

def blockD (g : Heis3) : Matrix Unit Unit (ZMod 7) :=
  Matrix.of fun _ _ => (2 : ZMod 7) ^ g.a.val

lemma blockD_one : blockD (1 : Heis3) = 1 := by
  ext _ _
  rw [Matrix.one_apply]
  dsimp [blockD]
  simp

lemma blockD_mul (x y : Heis3) : blockD (x * y) = blockD x * blockD y := by
  ext _ _
  dsimp [blockD, Matrix.mul_apply]
  rw [Finset.univ_unique, Finset.sum_singleton, ← pow_add]
  apply pow_two_mod_three
  simp only [Heis3.mul_a, ZMod.val_add]
  omega

def repMat (g : Heis3) : Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7) :=
  Matrix.fromBlocks (blockA g) 0 0 (blockD g)

def repHom : Heis3 →* Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7) where
  toFun := repMat
  map_one' := by
    dsimp [repMat]
    rw [blockA_one, blockD_one, Matrix.fromBlocks_one]
  map_mul' x y := by
    dsimp [repMat]
    rw [Matrix.fromBlocks_multiply]
    simp [blockA_mul, blockD_mul]

def rho : Heis3 →* Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7) :=
  MonoidHom.toHomUnits repHom

lemma rho_injective : Function.Injective rho := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmat : repMat g = 1 := congrArg Units.val hg
  have hA : blockA g = 1 := by
    ext i j
    have := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hmat
    simpa [repMat, Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using this
  have ha0 : g.a = 0 := by
    have h00 := congrArg (fun M => M 0 0) hA
    dsimp [blockA] at h00
    rw [Matrix.one_apply] at h00
    simp only [zero_add, ZMod.val_zero, mul_zero, add_zero, ↓reduceIte] at h00
    by_contra hne
    simp [hne] at h00
  have hc0 : g.c = 0 := by
    have h00 := congrArg (fun M => M 0 0) hA
    dsimp [blockA] at h00
    rw [Matrix.one_apply] at h00
    simp only [ha0, add_zero, ↓reduceIte, ZMod.val_zero, mul_zero] at h00
    have hgc := g.c
    fin_cases hgc <;> simp_all
  have hb0 : g.b = 0 := by
    have h11 := congrArg (fun M => M 1 1) hA
    dsimp [blockA] at h11
    rw [Matrix.one_apply] at h11
    simp only [ha0, add_zero, ↓reduceIte, hc0, ZMod.val_zero, zero_add] at h11
    have hgb := g.b
    fin_cases hgb <;> simp_all
  exact Heis3.ext ha0 hb0 hc0

def flipAut : Heis3 ≃* Heis3 where
  toFun g := ⟨g.b, -g.a, g.c - g.a * g.b⟩
  invFun g := ⟨-g.b, g.a, g.c + g.a * g.b⟩
  left_inv g := by apply Heis3.ext <;> dsimp <;> ring
  right_inv g := by apply Heis3.ext <;> dsimp <;> ring
  map_mul' x y := by apply Heis3.ext <;> simp <;> ring

lemma flipAut_fixesCenter : OMA.S_mo_130667.FixesCenter flipAut := by
  intro z hz
  obtain ⟨ha, hb⟩ := (mem_center_iff z).mp hz
  apply Heis3.ext <;> dsimp only [flipAut]
  · exact hb.trans ha.symm
  · simp [ha, hb]
  · simp [ha, hb]

lemma flipAut_not_induced : ¬ OMA.S_mo_130667.InducedBySL rho flipAut := by
  rintro ⟨s, hs⟩
  have h1 := congrArg (fun u => Matrix.trace (u : Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)))
    (hs ⟨0, 1, 0⟩)
  have hflip : flipAut ⟨0, 1, 0⟩ = ⟨1, 0, 0⟩ := by
    apply Heis3.ext <;> dsimp [flipAut] <;> ring
  rw [hflip] at h1
  have hconj : Matrix.trace ((Matrix.SpecialLinearGroup.toGL s * rho ⟨0, 1, 0⟩ *
      (Matrix.SpecialLinearGroup.toGL s)⁻¹ :
      Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
      Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) =
      Matrix.trace ((rho ⟨0, 1, 0⟩ :
        Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
        Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) := by
    have hmul : ((Matrix.SpecialLinearGroup.toGL s * rho ⟨0, 1, 0⟩ *
        (Matrix.SpecialLinearGroup.toGL s)⁻¹ :
        Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
        Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) =
        (s : Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) *
        (rho ⟨0, 1, 0⟩ : Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) *
        ((Matrix.SpecialLinearGroup.toGL s)⁻¹ :
          Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) := rfl
    rw [hmul, Matrix.trace_mul_cycle]
    have hinv : (((Matrix.SpecialLinearGroup.toGL s)⁻¹ :
        Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
        Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) *
        (s : Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) = 1 := by
      have := inv_mul_cancel (Matrix.SpecialLinearGroup.toGL s)
      exact congrArg Units.val this
    rw [hinv, one_mul]
  rw [hconj] at h1
  have htr1 : Matrix.trace ((rho ⟨1, 0, 0⟩ :
      Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
      Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) = 2 := by
    change Matrix.trace (repMat ⟨1, 0, 0⟩) = 2
    dsimp [repMat]
    rw [Matrix.trace_fromBlocks]
    have hA : Matrix.trace (blockA ⟨1, 0, 0⟩) = 0 := by
      dsimp [Matrix.trace, blockA]
      rw [Finset.sum_eq_zero]
      intro i _
      have hi : i + (1 : ZMod 3) ≠ i := by
        intro h
        have : (1 : ZMod 3) = 0 := by linear_combination h
        revert this; decide
      simp [hi]
    have hD : Matrix.trace (blockD ⟨1, 0, 0⟩) = 2 := by
      dsimp [Matrix.trace, blockD]
      simp
    rw [hA, hD, zero_add]
  have htr2 : Matrix.trace ((rho ⟨0, 1, 0⟩ :
      Matrix.GeneralLinearGroup (ZMod 3 ⊕ Unit) (ZMod 7)) :
      Matrix (ZMod 3 ⊕ Unit) (ZMod 3 ⊕ Unit) (ZMod 7)) = 1 := by
    change Matrix.trace (repMat ⟨0, 1, 0⟩) = 1
    dsimp [repMat]
    rw [Matrix.trace_fromBlocks]
    have hA : Matrix.trace (blockA ⟨0, 1, 0⟩) = 0 := by
      dsimp [Matrix.trace, blockA]
      simp [ZMod.sum_univ_three]
    have hD : Matrix.trace (blockD ⟨0, 1, 0⟩) = 1 := by
      dsimp [Matrix.trace, blockD]
      simp
    rw [hA, hD, zero_add]
  rw [htr1, htr2] at h1
  revert h1; decide

end Mo130667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro hmain
  have hex : OMA.S_mo_130667.Extraspecial Mo130667.Heis3 3 :=
    ⟨Mo130667.card_center_eq, Mo130667.commutator_eq_center, Mo130667.frattini_eq_center⟩
  have hres := hmain Mo130667.Heis3 3 1 (by decide) (by decide)
    Mo130667.Heis3.card_eq hex (ZMod 7) (ZMod 3 ⊕ Unit) Mo130667.rho Mo130667.rho_injective
  exact Mo130667.flipAut_not_induced (hres.1 Mo130667.flipAut Mo130667.flipAut_fixesCenter)
