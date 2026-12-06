import OMAStatements.S_mo_431492

noncomputable section

namespace Sol431492

open Function DihedralGroup

abbrev V := Multiplicative (ZMod 2 × ZMod 2)
abbrev D8 := DihedralGroup 4

/-! Section 0: the dihedral group of order 8 over the Klein four-group -/

def qf : D8 → V
  | r i => Multiplicative.ofAdd (((i.val : ℕ) : ZMod 2), 0)
  | sr i => Multiplicative.ofAdd (((i.val : ℕ) : ZMod 2), 1)

theorem qf_mul : ∀ a b : D8, qf (a * b) = qf a * qf b := by decide

def q : D8 →* V where
  toFun := qf
  map_one' := by decide
  map_mul' := qf_mul

def sec (v : V) : D8 :=
  if (Multiplicative.toAdd v).2 = 0 then r (((Multiplicative.toAdd v).1.val : ℕ) : ZMod 4)
  else sr (((Multiplicative.toAdd v).1.val : ℕ) : ZMod 4)

theorem q_sec : ∀ v : V, q (sec v) = v := by decide

theorem ker_q : ∀ d : D8, q d = 1 → d = r 0 ∨ d = r 2 := by decide

theorem r2_comm : ∀ d : D8, d * r 2 = r 2 * d := by decide

theorem r2_sq : (r 2 : D8) * r 2 = 1 := by decide

theorem r2_ne_one : (r 2 : D8) ≠ 1 := by decide

theorem comm_lift : ∀ a b : D8, q a = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) →
    q b = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) → a * b * a⁻¹ * b⁻¹ = r 2 := by
  decide

theorem V_sq : ∀ v : V, v * v = 1 := by decide

/-! Section 1 (worker U): the upper bound -/

namespace U

theorem normal_of_le_center {H : Type} [Group H] (N : Subgroup H)
    (hN : N ≤ Subgroup.center H) : N.Normal := by
  constructor
  intro n hn g
  have h1 : g * n = n * g := (Subgroup.mem_center_iff.mp (hN hn)) g
  rw [h1, mul_assoc, mul_inv_cancel, mul_one]
  exact hn

theorem card_finset {H : Type} [Group H] (T : Finset H)
    (hc : ∀ s ∈ T, s ∈ Subgroup.center H ∧ s * s = 1) :
    Nat.card (Subgroup.closure (T : Set H)) ≤ 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp
  | insert a T ha ih =>
    have hT : ∀ s ∈ T, s ∈ Subgroup.center H ∧ s * s = 1 :=
      fun s hs => hc s (Finset.mem_insert_of_mem hs)
    have haC := hc a (Finset.mem_insert_self a T)
    have hle : Subgroup.zpowers a ≤ Subgroup.center H := Subgroup.zpowers_le.mpr haC.1
    have hN : (Subgroup.zpowers a).Normal := normal_of_le_center _ hle
    have hcardN : Nat.card (Subgroup.zpowers a) ≤ 2 := by
      rw [Nat.card_zpowers]
      apply orderOf_le_of_pow_eq_one (by norm_num)
      rw [pow_two]
      exact haC.2
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
      Finset.card_insert_of_notMem ha]
    have key : Nat.card ((Subgroup.zpowers a ⊔ Subgroup.closure (T : Set H) : Subgroup H) : Set H)
        ≤ Nat.card (Subgroup.zpowers a : Set H) *
          Nat.card (Subgroup.closure (T : Set H) : Set H) := by
      rw [Subgroup.normal_mul]
      exact Set.natCard_mul_le
    calc Nat.card (Subgroup.zpowers a ⊔ Subgroup.closure (T : Set H) : Subgroup H)
        ≤ Nat.card (Subgroup.zpowers a) * Nat.card (Subgroup.closure (T : Set H)) := key
      _ ≤ 2 * 2 ^ T.card := Nat.mul_le_mul hcardN (ih hT)
      _ = 2 ^ (T.card + 1) := by rw [pow_succ, mul_comm]

end U

theorem card_closure_le {H : Type} [Group H] (S : Set H) (hS : S.Finite)
    (hc : ∀ s ∈ S, s ∈ Subgroup.center H ∧ s * s = 1) :
    Nat.card (Subgroup.closure S) ≤ 2 ^ S.ncard := by
  classical
  have h := U.card_finset hS.toFinset (fun s hs => hc s ((Set.Finite.mem_toFinset hS).mp hs))
  rw [Set.Finite.coe_toFinset] at h
  rw [Set.ncard_eq_toFinset_card S hS]
  exact h

theorem upper {ι : Type} {H : Type} [Group H] [Finite H] (γ : FreeGroup ι →* H)
    (R : Set (FreeGroup ι)) (hR : R.Finite)
    (hc : ∀ m ∈ Subgroup.normalClosure R, γ m ∈ Subgroup.center H ∧ γ m * γ m = 1) :
    Nat.card ((Subgroup.normalClosure R).map γ) ≤ 2 ^ R.ncard := by
  classical
  have hR' : ∀ s ∈ γ '' R, s ∈ Subgroup.center H ∧ s * s = 1 := by
    rintro s ⟨r, hr, rfl⟩
    exact hc r (Subgroup.subset_normalClosure hr)
  have hBC : Subgroup.closure (γ '' R) ≤ Subgroup.center H := by
    rw [Subgroup.closure_le]
    intro s hs
    exact (hR' s hs).1
  have hBn : (Subgroup.closure (γ '' R)).Normal := U.normal_of_le_center _ hBC
  have hK : ((Subgroup.closure (γ '' R)).comap γ).Normal := hBn.comap γ
  have hRK : R ⊆ (Subgroup.closure (γ '' R)).comap γ := by
    intro r hr
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    exact Subgroup.subset_closure ⟨r, hr, rfl⟩
  have hNK : Subgroup.normalClosure R ≤ (Subgroup.closure (γ '' R)).comap γ :=
    Subgroup.normalClosure_le_normal hRK
  have hmap : (Subgroup.normalClosure R).map γ ≤ Subgroup.closure (γ '' R) :=
    Subgroup.map_le_iff_le_comap.mpr hNK
  calc Nat.card ((Subgroup.normalClosure R).map γ)
      ≤ Nat.card (Subgroup.closure (γ '' R)) := Subgroup.card_le_of_le hmap
    _ ≤ 2 ^ (γ '' R).ncard := card_closure_le _ (hR.image γ) hR'
    _ ≤ 2 ^ R.ncard := Nat.pow_le_pow_right (by norm_num) (Set.ncard_image_le hR)

/-! Section 2 (worker A): the abelian part -/

theorem index_range_sq {M : Type} [CommGroup M] [Finite M] :
    (powMonoidHom 2 : M →* M).range.index = Nat.card (powMonoidHom 2 : M →* M).ker := by
  have h1 := (powMonoidHom 2 : M →* M).range.card_mul_index
  have h2 := (powMonoidHom 2 : M →* M).ker.card_mul_index
  rw [Subgroup.index_ker] at h2
  have hpos : 0 < Nat.card (powMonoidHom 2 : M →* M).range := Nat.card_pos
  have h3 : Nat.card (powMonoidHom 2 : M →* M).range * (powMonoidHom 2 : M →* M).range.index =
      Nat.card (powMonoidHom 2 : M →* M).range * Nat.card (powMonoidHom 2 : M →* M).ker := by
    rw [h1, ← h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos h3

abbrev Q (n : ℕ) := Multiplicative (Fin n → ZMod 4)

def ρ (n : ℕ) : FreeGroup (Fin n) →* Q n :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (Pi.single i (1 : ZMod 4)))

theorem ρ_surj (n : ℕ) : Surjective (ρ n) := by
  intro x
  have hgen : ∀ i : Fin n,
      Multiplicative.ofAdd (Pi.single i (1 : ZMod 4)) ∈ (ρ n).range := by
    intro i
    exact ⟨FreeGroup.of i, by simp [ρ]⟩
  have hx : x = ∏ i : Fin n,
      (Multiplicative.ofAdd (Pi.single i (1 : ZMod 4)) : Q n) ^ (Multiplicative.toAdd x i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    simp only [toAdd_pow, toAdd_ofAdd]
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hmem : x ∈ (ρ n).range := by
    rw [hx]
    exact Subgroup.prod_mem _ (fun i _ => Subgroup.pow_mem _ (hgen i) _)
  exact hmem

variable {n : ℕ}

def M (π : FreeGroup (Fin n) →* V) : Subgroup (Q n) := π.ker.map (ρ n)

theorem sq_mem (π : FreeGroup (Fin n) →* V) (x : Q n) : x ^ 2 ∈ M π := by
  obtain ⟨f, rfl⟩ := ρ_surj n x
  rw [M, Subgroup.mem_map]
  refine ⟨f ^ 2, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_pow, pow_two]
    exact V_sq _
  · exact map_pow _ _ _

def M2 (π : FreeGroup (Fin n) →* V) : Subgroup (Q n) := (M π).map (powMonoidHom 2)

def α (π : FreeGroup (Fin n) →* V) : FreeGroup (Fin n) →* Q n ⧸ M2 π :=
  (QuotientGroup.mk' (M2 π)).comp (ρ n)

theorem alpha_sq (π : FreeGroup (Fin n) →* V) (m : FreeGroup (Fin n)) (hm : m ∈ π.ker) :
    α π m * α π m = 1 := by
  have h1 : ρ n m ∈ M π := Subgroup.mem_map_of_mem _ hm
  have h2 : ρ n m ^ 2 ∈ M2 π := Subgroup.mem_map_of_mem (powMonoidHom 2) h1
  simp only [α, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [← QuotientGroup.mk_mul, ← pow_two, QuotientGroup.eq_one_iff]
  exact h2

namespace A2

def bvec (c : Fin n → Bool) : Q n :=
  Multiplicative.ofAdd (fun i => if c i then (2 : ZMod 4) else 0)

theorem bvec_eq_sq (c : Fin n → Bool) :
    bvec c = (Multiplicative.ofAdd (fun i => if c i then (1 : ZMod 4) else 0) : Q n) ^ 2 := by
  rw [bvec, ← ofAdd_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply]
  cases c i
  · decide
  · decide

theorem bvec_sq (c : Fin n → Bool) : bvec c ^ 2 = 1 := by
  rw [bvec, ← ofAdd_nsmul, ← ofAdd_zero]
  congr 1
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply]
  cases c i
  · decide
  · decide

theorem bvec_inj : Injective (bvec : (Fin n → Bool) → Q n) := by
  intro c c' h
  funext i
  have h1 := congrFun (congrArg Multiplicative.toAdd h) i
  simp only [bvec, toAdd_ofAdd] at h1
  revert h1
  cases c i
  · cases c' i
    · intro _
      rfl
    · decide
  · cases c' i
    · decide
    · intro _
      rfl

theorem bvec_mem (π : FreeGroup (Fin n) →* V) (c : Fin n → Bool) : bvec c ∈ M π := by
  rw [bvec_eq_sq]
  exact sq_mem π _

def bker (π : FreeGroup (Fin n) →* V) (c : Fin n → Bool) :
    (powMonoidHom 2 : M π →* M π).ker :=
  ⟨⟨bvec c, bvec_mem π c⟩, by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact bvec_sq c⟩

theorem bker_inj (π : FreeGroup (Fin n) →* V) : Injective (bker π) := by
  intro c c' h
  apply bvec_inj
  have h1 := congrArg (fun x : (powMonoidHom 2 : M π →* M π).ker => ((x : M π) : Q n)) h
  exact h1

theorem card_ker_ge (π : FreeGroup (Fin n) →* V) :
    2 ^ n ≤ Nat.card (powMonoidHom 2 : M π →* M π).ker := by
  have h := Nat.card_le_card_of_injective (bker π) (bker_inj π)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin] at h
  exact h

theorem subgroupOf_eq (π : FreeGroup (Fin n) →* V) :
    (M2 π).subgroupOf (M π) = (powMonoidHom 2 : M π →* M π).range := by
  ext x
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    rw [powMonoidHom_apply, Subgroup.coe_pow]
    exact hyx
  · rintro ⟨y, hy⟩
    refine Subgroup.mem_map.mpr ⟨y, y.2, ?_⟩
    rw [← hy, powMonoidHom_apply, powMonoidHom_apply, Subgroup.coe_pow]

end A2

theorem card_alpha (π : FreeGroup (Fin n) →* V) : 2 ^ n ≤ Nat.card (π.ker.map (α π)) := by
  have e1 : π.ker.map (α π) = (M π).map (QuotientGroup.mk' (M2 π)) := by
    rw [M, Subgroup.map_map]
    rfl
  have e2 : Nat.card ((M π).map (QuotientGroup.mk' (M2 π))) =
      ((M2 π).subgroupOf (M π)).index := by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    rfl
  rw [e1, e2, A2.subgroupOf_eq, index_range_sq]
  exact A2.card_ker_ge π

/-! Section 3 (worker L): the lift to D8 and the lower bound -/

def φ (π : FreeGroup (Fin n) →* V) : FreeGroup (Fin n) →* D8 :=
  FreeGroup.lift (fun i => sec (π (FreeGroup.of i)))

theorem q_φ (π : FreeGroup (Fin n) →* V) : q.comp (φ π) = π := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, φ, FreeGroup.lift_apply_of]
  exact q_sec _

namespace L

theorem q_phi_apply (π : FreeGroup (Fin n) →* V) (x : FreeGroup (Fin n)) :
    q (φ π x) = π x := by
  have h := DFunLike.congr_fun (q_φ π) x
  rw [MonoidHom.comp_apply] at h
  exact h

theorem phi_ker (π : FreeGroup (Fin n) →* V) (m : FreeGroup (Fin n)) (hm : m ∈ π.ker) :
    φ π m = r 0 ∨ φ π m = r 2 := by
  apply ker_q
  rw [q_phi_apply]
  exact hm

theorem r0_eq_one : (r 0 : D8) = 1 := by decide

end L

def γ (π : FreeGroup (Fin n) →* V) : FreeGroup (Fin n) →* (Q n ⧸ M2 π) × D8 :=
  (α π).prod (φ π)

theorem γ_central (π : FreeGroup (Fin n) →* V) (m : FreeGroup (Fin n)) (hm : m ∈ π.ker) :
    γ π m ∈ Subgroup.center ((Q n ⧸ M2 π) × D8) ∧ γ π m * γ π m = 1 := by
  have hφ := L.phi_ker π m hm
  have hsq : φ π m * φ π m = 1 := by
    rcases hφ with h | h
    · rw [h, L.r0_eq_one, mul_one]
    · rw [h]
      exact r2_sq
  have hcen : ∀ d : D8, d * φ π m = φ π m * d := by
    intro d
    rcases hφ with h | h
    · rw [h, L.r0_eq_one, mul_one, one_mul]
    · rw [h]
      exact r2_comm d
  constructor
  · rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨a, d⟩ := g
    simp only [γ, MonoidHom.prod_apply, Prod.mk_mul_mk]
    rw [mul_comm a, hcen d]
  · simp only [γ, MonoidHom.prod_apply, Prod.mk_mul_mk]
    rw [alpha_sq π m hm, hsq]
    rfl

theorem lower (π : FreeGroup (Fin n) →* V) (hπ : Surjective π) :
    2 ^ (n + 1) ≤ Nat.card (π.ker.map (γ π)) := by
  obtain ⟨f1, hf1⟩ := hπ (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
  obtain ⟨f2, hf2⟩ := hπ (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))
  have hwN : f1 * f2 * f1⁻¹ * f2⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_comm (π f1) (π f2)]
    group
  have hαw : α π (f1 * f2 * f1⁻¹ * f2⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (α π f1) (α π f2)]
    group
  have hφw : φ π (f1 * f2 * f1⁻¹ * f2⁻¹) = r 2 := by
    simp only [map_mul, map_inv]
    apply comm_lift
    · rw [L.q_phi_apply, hf1]
    · rw [L.q_phi_apply, hf2]
  have hord : orderOf (r 2 : D8) = 2 := by
    apply orderOf_eq_prime
    · rw [sq]
      exact r2_sq
    · exact r2_ne_one
  have hZcard : Nat.card (Subgroup.zpowers (r 2 : D8)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hZmem : ∀ z ∈ Subgroup.zpowers (r 2 : D8), z = 1 ∨ z = r 2 := by
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← zpow_mod_orderOf, hord, Nat.cast_ofNat]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left
      rw [h, zpow_zero]
    · right
      rw [h, zpow_one]
  have hPle : (π.ker.map (α π)).prod (Subgroup.zpowers (r 2 : D8)) ≤ π.ker.map (γ π) := by
    intro p hp
    rw [Subgroup.mem_prod] at hp
    obtain ⟨ha, hz⟩ := hp
    obtain ⟨m, hm, hma⟩ := Subgroup.mem_map.mp ha
    rw [Subgroup.mem_map]
    rcases L.phi_ker π m hm with h | h
    · rcases hZmem p.2 hz with hz' | hz'
      · refine ⟨m, hm, ?_⟩
        simp only [γ, MonoidHom.prod_apply]
        rw [hma, h, L.r0_eq_one, ← hz']
      · refine ⟨m * (f1 * f2 * f1⁻¹ * f2⁻¹), π.ker.mul_mem hm hwN, ?_⟩
        simp only [γ, MonoidHom.prod_apply]
        rw [map_mul (α π) m, map_mul (φ π) m]
        rw [hma, h, L.r0_eq_one, hαw, hφw, mul_one, one_mul, ← hz']
    · rcases hZmem p.2 hz with hz' | hz'
      · refine ⟨m * (f1 * f2 * f1⁻¹ * f2⁻¹), π.ker.mul_mem hm hwN, ?_⟩
        simp only [γ, MonoidHom.prod_apply]
        rw [map_mul (α π) m, map_mul (φ π) m]
        rw [hma, h, hαw, hφw, mul_one, r2_sq, ← hz']
      · refine ⟨m, hm, ?_⟩
        simp only [γ, MonoidHom.prod_apply]
        rw [hma, h, ← hz']
  have hPcard : Nat.card ((π.ker.map (α π)).prod (Subgroup.zpowers (r 2 : D8))) =
      Nat.card (π.ker.map (α π)) * 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, hZcard]
  calc 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    _ ≤ Nat.card (π.ker.map (α π)) * 2 := Nat.mul_le_mul_right 2 (card_alpha π)
    _ = Nat.card ((π.ker.map (α π)).prod (Subgroup.zpowers (r 2 : D8))) := hPcard.symm
    _ ≤ Nat.card (π.ker.map (γ π)) := Subgroup.card_le_of_le hPle

/-! Section 4: assembly -/

theorem key (π : FreeGroup (Fin n) →* V) (hπ : Surjective π) (R : Set (FreeGroup (Fin n)))
    (hR : R.Finite) (hN : Subgroup.normalClosure R = π.ker) : n < R.ncard := by
  have hup := upper (γ π) R hR (fun m hm => γ_central π m (hN ▸ hm))
  rw [hN] at hup
  have hlow := lower π hπ
  have h := le_trans hlow hup
  have h2 : n + 1 ≤ R.ncard := (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  omega

end Sol431492

theorem OMA.solution : type_of% @OMA.S_mo_431492.main := by
  refine ⟨Sol431492.V, inferInstance, inferInstance, ?_⟩
  intro n R hR ⟨e⟩
  let π : FreeGroup (Fin n) →* Sol431492.V := e.toMonoidHom.comp (PresentedGroup.mk R)
  have hπ : Function.Surjective π := by
    intro v
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure R) (e.symm v)
    refine ⟨x, ?_⟩
    change e (PresentedGroup.mk R x) = v
    have hx' : PresentedGroup.mk R x = e.symm v := hx
    rw [hx', MulEquiv.apply_symm_apply]
  have hN : Subgroup.normalClosure R = π.ker := by
    ext x
    rw [MonoidHom.mem_ker]
    change x ∈ Subgroup.normalClosure R ↔ e (PresentedGroup.mk R x) = 1
    rw [MulEquiv.map_eq_one_iff]
    change x ∈ Subgroup.normalClosure R ↔ (QuotientGroup.mk x : PresentedGroup R) = 1
    rw [QuotientGroup.eq_one_iff]
  exact Sol431492.key π hπ R hR hN
