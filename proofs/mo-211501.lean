import OMAStatements.S_mo_211501

namespace OMA.MoAux
open SemidirectProduct Topology OMA.S_mo_211501 commutatorElement Filter
universe v

lemma liftCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {f : X → Y} (hf : IsOpenQuotientMap f) [CompactSpace Y] :
    ∃ S : Set X, IsCompact S ∧ Set.SurjOn f S Set.univ := by
  classical
  choose s hs hmem using fun x : X ↦ exists_compact_mem_nhds x
  choose g hg using hf.surjective
  obtain ⟨t, _, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set Y)).elim_nhds_subcover
    (fun y => f '' s (g y)) (fun y _ => by
      have h := hf.isOpenMap.image_mem_nhds (hmem (g y))
      rw [hg y] at h
      exact h)
  refine ⟨⋃ y ∈ t, s (g y), t.isCompact_biUnion (fun y _ => hs (g y)), ?_⟩
  intro y hy
  obtain ⟨z, hz, x, hx, he⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact ⟨x, Set.mem_iUnion₂.mpr ⟨z, hz, hx⟩, he⟩

lemma central_ker_nilpotent {X Y : Type*} [Group X] [Group Y] [Group.IsNilpotent Y]
    (f : X →* Y) (hf : f.ker ≤ Subgroup.center X) : Group.IsNilpotent X := by
  have step (n : ℕ) (x : X) (h : f x ∈ Subgroup.upperCentralSeries Y n) :
      x ∈ Subgroup.upperCentralSeries X (n+1) := by
    induction n generalizing x with
    | zero =>
      simpa using hf (by simpa using h)
    | succ n ih =>
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply ih
      rw [map_commutatorElement]
      exact Subgroup.mem_upperCentralSeries_succ_iff.mp h (f y)
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent' (G := Y)
  refine ⟨⟨n+1, eq_top_iff.mpr (fun x _ => step n x ?_)⟩⟩
  simp [hn]

def conjFin {X : Type*} [Group X] (F : Subgroup X) [F.Normal] : X →* MulAut F :=
  F.normalizerMonoidHom.comp ((MonoidHom.id X).codRestrict (Subgroup.normalizer (F : Set X))
    (fun x => by rw [Subgroup.normalizer_eq_top F]; exact Subgroup.mem_top x))

lemma conjFin_apply {X : Type*} [Group X] (F : Subgroup X) [F.Normal] (x : X) (a : F) :
    ((conjFin F x a : F) : X) = x * a * x⁻¹ := rfl

section
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]

lemma closedConjFin (F : Subgroup X) [F.Normal] : IsClosed ((conjFin F).ker : Set X) := by
  rw [show ((conjFin F).ker : Set X) = ⋂ a : F, { x | x * (a : X) * x⁻¹ = a } by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_ker]
    constructor
    · intro h a
      rw [← conjFin_apply, h]; rfl
    · intro h
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change ((conjFin F x a : F) : X) = a
      rw [conjFin_apply]
      exact h a]
  exact isClosed_iInter fun a => isClosed_eq ((continuous_id.mul continuous_const).mul continuous_inv) continuous_const

lemma npc_finite [LocallyCompactSpace X] (F : Subgroup X) [F.Normal] [Finite F]
    (h : NilpotentByCompact (X ⧸ F)) : NilpotentByCompact X := by
  obtain ⟨P, hp, _, hn, hc⟩ := h
  let : P.Normal := hp
  let : Group.IsNilpotent P := hn
  let : CompactSpace ((X ⧸ F) ⧸ P) := hc
  let q := QuotientGroup.mk' F
  let j := QuotientGroup.mk' P
  let f := j.comp q
  let B := f.ker
  let C := conjFin F
  let L := B ⊓ C.ker
  let : L.Normal := inferInstanceAs (B ⊓ C.ker).Normal
  have hf : IsOpenQuotientMap f :=
    (QuotientGroup.isOpenQuotientMap_mk (N := P)).comp (QuotientGroup.isOpenQuotientMap_mk (N := F))
  have hLc : IsClosed (L : Set X) :=
    (isClosed_singleton.preimage hf.continuous).inter (closedConjFin F)
  let g : L →* P := (q.comp L.subtype).codRestrict P (fun x =>
    (QuotientGroup.eq_one_iff (q x)).mp x.property.1)
  have hg : g.ker ≤ Subgroup.center L := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hxF : (x : X) ∈ F := (QuotientGroup.eq_one_iff (x : X)).mp (congrArg Subtype.val hx)
    have hyC : C y = 1 := y.property.2
    have he := conjFin_apply F y ⟨x, hxF⟩
    rw [show conjFin F y = 1 from hyC] at he
    apply Subtype.ext
    change (y : X) * x = (x : X) * y
    exact (mul_inv_eq_iff_eq_mul).mp he.symm
  refine ⟨L, inferInstance, hLc, central_ker_nilpotent g hg, ⟨?_⟩⟩
  obtain ⟨S, hS, hSur⟩ := liftCompact hf
  classical
  let D : Set X := Set.range (fun a : Set.range (C.comp B.subtype) =>
    ((Classical.choose a.property : B) : X))
  have hD : IsCompact D := (Set.finite_range _).isCompact
  have hU : Set.univ = (fun p : X × X => QuotientGroup.mk' L (p.1 * p.2)) '' (S ×ˢ D) := by
    symm
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L v
    obtain ⟨s, hs, hfs⟩ := hSur (Set.mem_univ (f x))
    have hb : s⁻¹ * x ∈ B := by change f (s⁻¹ * x) = 1; simp [hfs]
    let b : B := ⟨s⁻¹ * x, hb⟩
    let a : Set.range (C.comp B.subtype) := ⟨C b, ⟨b, rfl⟩⟩
    let d : B := Classical.choose a.property
    have hd : C d = C b := Classical.choose_spec a.property
    refine ⟨(s, d), ⟨hs, ⟨a, rfl⟩⟩, ?_⟩
    have hl : (d : X)⁻¹ * b ∈ L := ⟨B.mul_mem (B.inv_mem d.property) hb, by change C (_ * _) = 1; simp [hd]⟩
    have hmul : x = (s * (d : X)) * ((d : X)⁻¹ * b) := by dsimp [b]; group
    have hz : QuotientGroup.mk' L ((d : X)⁻¹ * b) = 1 := (QuotientGroup.eq_one_iff _).mpr hl
    change QuotientGroup.mk' L (s * d) = QuotientGroup.mk' L x
    rw [hmul, map_mul (QuotientGroup.mk' L) (s * (d : X)), hz, mul_one]
  rw [hU]
  exact (hS.prod hD).image (QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_snd))

end

abbrev R (i : ℕ) := ZMod (2^(i+1)+1)
abbrev A := (i : ℕ) → R i
abbrev K := Multiplicative A
abbrev Z := Multiplicative (ULift.{v} ℤ)

lemma two_pow_eq (i : ℕ) : (2 : R i) ^ (i+1) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self' (2^(i+1)))

def u : Aˣ where
  val := fun _ => 2
  inv := fun i => -(2 ^ i)
  val_inv := by
    funext i
    change (2 : R i) * -(2 ^ i) = 1
    rw [mul_neg, mul_comm (2 : R i), ← pow_succ, two_pow_eq, neg_neg]
  inv_val := by
    funext i
    change -(2 ^ i) * (2 : R i) = 1
    rw [neg_mul, ← pow_succ, two_pow_eq, neg_neg]

def act : Z.{v} →* MulAut K where
  toFun z :=
    { toFun := fun a => Multiplicative.ofAdd ((↑(u ^ z.toAdd.down) : A) * a.toAdd)
      invFun := fun a => Multiplicative.ofAdd ((↑((u ^ z.toAdd.down)⁻¹) : A) * a.toAdd)
      left_inv := by intro a; change Multiplicative.ofAdd (_ * (_ * a.toAdd)) = a; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; rfl
      right_inv := by intro a; change Multiplicative.ofAdd (_ * (_ * a.toAdd)) = a; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; rfl
      map_mul' := by intro a b; change Multiplicative.ofAdd (_ * (a.toAdd + b.toAdd)) = _; rw [mul_add]; rfl }
  map_one' := by apply MulEquiv.ext; intro a; change Multiplicative.ofAdd ((↑(u ^ (0 : ℤ)) : A) * a.toAdd) = a; simp
  map_mul' := by
    intro z w
    apply MulEquiv.ext
    intro a
    change Multiplicative.ofAdd ((↑(u ^ (z.toAdd.down + w.toAdd.down)) : A) * a.toAdd) = Multiplicative.ofAdd ((↑(u ^ z.toAdd.down) : A) * ((↑(u ^ w.toAdd.down) : A) * a.toAdd))
    rw [zpow_add, Units.val_mul, mul_assoc]

abbrev G := K ⋊[act.{v}] Z.{v}
instance (i : ℕ) : TopologicalSpace (ZMod (2^(i+1)+1)) := ⊥
instance (i : ℕ) : DiscreteTopology (ZMod (2^(i+1)+1)) := ⟨rfl⟩
instance (i : ℕ) : NeZero (2^(i+1)+1 : ℕ) := ⟨by omega⟩
instance : TopologicalSpace (Multiplicative (ULift.{v} ℤ)) := inferInstanceAs (TopologicalSpace (ULift.{v} ℤ))
instance : DiscreteTopology (Multiplicative (ULift.{v} ℤ)) := inferInstanceAs (DiscreteTopology (ULift.{v} ℤ))

abbrev coords (g : G.{v}) : A × Z.{v} := (g.left.toAdd, g.right)
instance : TopologicalSpace (K ⋊[act.{v}] Z.{v}) := TopologicalSpace.induced coords (inferInstance : TopologicalSpace (A × Z.{v}))

def coordHomeo : G.{v} ≃ₜ A × Z.{v} where
  toFun := coords
  invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

lemma cont_right : Continuous (fun g : G.{v} => g.right) := continuous_snd.comp coordHomeo.continuous
lemma cont_left : Continuous (fun g : G.{v} => g.left.toAdd) := continuous_fst.comp coordHomeo.continuous
lemma cont_inl : Continuous (fun a : A => (inl (φ := act.{v}) (Multiplicative.ofAdd a))) :=
  coordHomeo.continuous_symm.comp (continuous_id.prodMk continuous_const)

instance : T2Space (K ⋊[act.{v}] Z.{v}) := coordHomeo.isEmbedding.t2Space
instance : LocallyCompactSpace (K ⋊[act.{v}] Z.{v}) := coordHomeo.isOpenEmbedding.locallyCompactSpace

instance : IsTopologicalGroup (K ⋊[act.{v}] Z.{v}) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      change Continuous (fun p : G.{v} × G.{v} => p.1.left.toAdd i + (↑(u ^ p.1.right.toAdd.down) : A) i * p.2.left.toAdd i)
      exact (continuous_apply i |>.comp (cont_left.comp continuous_fst)).add
        ((continuous_of_discreteTopology (f := fun z : Z.{v} => (↑(u ^ z.toAdd.down) : A) i) |>.comp (cont_right.comp continuous_fst)).mul
          (continuous_apply i |>.comp (cont_left.comp continuous_snd)))
    · exact (cont_right.comp continuous_fst).mul (cont_right.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      change Continuous (fun g : G.{v} => (↑(u ^ (g.right⁻¹).toAdd.down) : A) i * (-(g.left.toAdd i)))
      exact ((continuous_of_discreteTopology (f := fun z : Z.{v} => (↑(u ^ (z⁻¹).toAdd.down) : A) i)).comp cont_right).mul
        ((continuous_apply i).comp cont_left).neg
    · exact cont_right.inv

abbrev incl (a : A) : G.{v} := inl (Multiplicative.ofAdd a)
abbrev tgen : G.{v} := inr (Multiplicative.ofAdd (ULift.up 1) : Z.{v})

lemma incl_add (a b : A) : incl.{v} (a+b) = incl a * incl b :=
  map_mul (inl (φ := act.{v})) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

lemma inr_pow (z : Z.{v}) : (inr (φ := act.{v}) z) = tgen ^ z.toAdd.down := by
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ULift.down_injective
  change z.toAdd.down = z.toAdd.down * 1
  rw [mul_one]

lemma genG : ∃ S : Set G.{v}, IsCompact S ∧ Subgroup.closure S = ⊤ := by
  let S := insert tgen (Set.range incl.{v})
  refine ⟨S, (isCompact_range cont_inl).insert _, eq_top_iff.mpr fun g _ => ?_⟩
  rw [← inl_left_mul_inr_right g, inr_pow]
  exact (Subgroup.closure S).mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    ((Subgroup.closure S).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)

lemma conj_incl (t : G.{v}) (a : A) : t * incl a * t⁻¹ = incl ((↑(u ^ t.right.toAdd.down) : A) * a) := by
  have h : inr (φ := act.{v}) t.right * incl a = incl ((↑(u ^ t.right.toAdd.down) : A) * a) * inr t.right := by
    rw [← mul_inv_eq_iff_eq_mul]
    change inr t.right * incl a * (inr t.right)⁻¹ = inl (act t.right (Multiplicative.ofAdd a))
    rw [← map_inv]
    exact (inl_aut _ _).symm
  have hc : Commute (inl (φ := act.{v}) t.left) (incl ((↑(u ^ t.right.toAdd.down) : A) * a)) :=
    (Commute.all _ _).map inl
  apply (mul_inv_eq_iff_eq_mul).2
  calc
    t * incl a = (inl t.left * inr t.right) * incl a := by rw [inl_left_mul_inr_right]
    _ = incl ((↑(u ^ t.right.toAdd.down) : A) * a) * t := by
      rw [mul_assoc, h, ← mul_assoc, hc.eq, mul_assoc, inl_left_mul_inr_right]

lemma comm_incl (t : G.{v}) (a : A) : ⁅t, incl a⁆ = incl (((↑(u ^ t.right.toAdd.down) : A) - 1) * a) := by
  rw [commutatorElement_def, conj_incl, ← map_inv, ← map_mul, sub_mul, one_mul, sub_eq_add_neg]
  rfl

lemma pos_of_cocompact (N : Subgroup G.{v}) [N.Normal] [CompactSpace (G.{v} ⧸ N)] :
    ∃ t : N, 0 < (t : G.{v}).right.toAdd.down := by
  by_contra! h
  have hn : N ≤ (rightHom (φ := act.{v})).ker := by
    intro t ht
    have h1 := h ⟨t, ht⟩
    have h2 := h ⟨t⁻¹, N.inv_mem ht⟩
    change t.right.toAdd.down ≤ 0 at h1
    change -t.right.toAdd.down ≤ 0 at h2
    change t.right = 1
    apply Multiplicative.toAdd.injective
    apply ULift.down_injective
    change t.right.toAdd.down = 0
    omega
  let f := QuotientGroup.lift N rightHom hn
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr cont_right
  have hsur : Function.Surjective f := fun z => ⟨QuotientGroup.mk' N (inr z), rfl⟩
  let : CompactSpace Z.{v} := ⟨hsur.range_eq ▸ isCompact_range hf⟩
  exact Infinite.not_finite (α := Z.{v}) finite_of_compact_of_discrete

lemma delta_ne (n : ℕ) (hn : 0 < n) (k : ℕ) : ((↑(u ^ n) : A) - 1)^k ≠ 0 := by
  intro h
  let b := (2^n-1)^k
  have hp : 1 < (2 : ℕ)^n := one_lt_pow₀ (by norm_num) (by omega)
  have hb : 0 < b := pow_pos (by omega) _
  have hi : b < 2^(b+1)+1 := by have := Nat.lt_two_pow_self (n := b+1); omega
  have hv : (b : R b) = 0 := by
    have he := congrFun h b
    change (((2 : R b)^n - 1)^k : R b) = 0 at he
    simpa only [b, Nat.cast_pow, Nat.cast_sub (show 1 ≤ (2:ℕ)^n by omega), Nat.cast_one, Nat.cast_ofNat] using he
  exact (Nat.ne_of_gt hb) (by simpa [ZMod.val_natCast_of_lt hi] using congrArg ZMod.val hv)

set_option maxHeartbeats 1000000 in
lemma notNPC : ¬ NilpotentByCompact G.{v} := by
  rintro ⟨N, hn, _, hnil, hc⟩
  let : N.Normal := hn
  let : CompactSpace (G.{v} ⧸ N) := hc
  obtain ⟨t, ht⟩ := pos_of_cocompact N
  let d := (↑(u ^ (t : G.{v}).right.toAdd.down) : A) - 1
  let E (k : ℕ) : G.{v} := incl (d ^ k)
  have hh (k : ℕ) : ⁅(t : G.{v}), E k⁆ = E (k+1) := by
    change ⁅(t : G.{v}), incl (d^k)⁆ = incl (d^(k+1))
    rw [comm_incl, pow_succ']
  have hmem (k : ℕ) : E (k+1) ∈ N := by
    rw [← hh, commutatorElement_def]
    have hm : E k * (t : G.{v})⁻¹ * (E k)⁻¹ ∈ N := hn.conj_mem _ (N.inv_mem t.property) _
    simpa only [mul_assoc] using N.mul_mem t.property hm
  let e (k : ℕ) : N := ⟨E (k+1), hmem k⟩
  have hstep (k : ℕ) : ⁅t, e k⁆ = e (k+1) := Subtype.ext (hh (k+1))
  obtain ⟨c, hcs⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hlower (k : ℕ) : e k ∈ (⊤ : Subgroup N).lowerCentralSeries k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, ← hstep]
      have he : ⁅t, e k⁆ = ⁅e k, t⁆⁻¹ := by simp only [commutatorElement_def]; group
      rw [he]
      exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator ih (Subgroup.mem_top t))
  have hzero : e c = 1 := by simpa [hcs] using hlower c
  have hd : d^(c+1) = 0 := congrArg (fun x : N => (x : G.{v}).left.toAdd) hzero
  let n := (t : G.{v}).right.toAdd.down.toNat
  have hnz : (n : ℤ) = (t : G.{v}).right.toAdd.down := Int.toNat_of_nonneg ht.le
  have hnpos : 0 < n := by omega
  apply delta_ne n hnpos (c+1)
  simpa only [d, ← hnz, zpow_natCast] using hd

noncomputable def singleHom (i : ℕ) : Multiplicative (R i) →* G.{v} where
  toFun a := incl (Pi.single i a.toAdd)
  map_one' := by simp; rfl
  map_mul' a b := by
    rw [← map_mul]
    apply congrArg inl
    apply Multiplicative.toAdd.injective
    change Pi.single i (a.toAdd + b.toAdd) = Pi.single i a.toAdd + Pi.single i b.toAdd
    exact Pi.single_add _ _ _

noncomputable abbrev block (i : ℕ) : Subgroup G.{v} := (singleHom i).range

instance (i : ℕ) : (block.{v} i).Normal where
  conj_mem x hx g := by
    obtain ⟨a, rfl⟩ := hx
    change g * incl (Pi.single i a.toAdd) * g⁻¹ ∈ block i
    rw [conj_incl]
    let c : A := ↑(u ^ g.right.toAdd.down)
    refine ⟨Multiplicative.ofAdd (c i * a.toAdd), ?_⟩
    apply congrArg incl
    funext j
    by_cases hj : j = i
    · subst j; simp [c]
    · simp [Pi.single_eq_of_ne hj]

lemma closed_kills (N : Subgroup G.{v}) (hN : IsClosed (N : Set G.{v}))
    (hb : ∀ i, block i ≤ N) (a : A) : incl a ∈ N := by
  classical
  let s (n : ℕ) : A := ∑ i ∈ Finset.range n, Pi.single i (a i)
  have hlim : Tendsto s atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    symm
    change (∑ j ∈ Finset.range n, Pi.single j (a j)) i = a i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro h; exact (h (Finset.mem_range.mpr hn)).elim
  apply hN.mem_of_tendsto (cont_inl.continuousAt.tendsto.comp hlim)
  apply Eventually.of_forall
  intro n
  change incl (∑ i ∈ Finset.range n, Pi.single i (a i)) ∈ N
  induction Finset.range n using Finset.induction_on with
  | empty => simp; exact N.one_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, incl_add]
    exact N.mul_mem (hb i ⟨Multiplicative.ofAdd (a i), rfl⟩) ih

lemma quotient_nil_of_blocks (N : Subgroup G.{v}) [N.Normal] (hN : IsClosed (N : Set G.{v}))
    (hb : ∀ i, block i ≤ N) : NilpotentByCompact (G.{v} ⧸ N) := by
  let q := QuotientGroup.mk' N
  let f := q.comp inr
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N v
    refine ⟨g.right, ?_⟩
    change q (inr g.right) = q g
    have hz : q (inl g.left) = 1 := (QuotientGroup.eq_one_iff _).mpr (closed_kills N hN hb g.left.toAdd)
    calc
      q (inr g.right) = q (inl g.left * inr g.right) := by rw [map_mul, hz, one_mul]
      _ = q g := by rw [inl_left_mul_inr_right]
  refine ⟨⊤, inferInstance, by simp, ?_, ?_⟩
  · exact Group.nilpotent_of_surjective (f.codRestrict ⊤ (fun _ => Subgroup.mem_top _))
      (fun x => let ⟨z,hz⟩ := hs x; ⟨z, Subtype.ext hz⟩)
  · infer_instance

lemma finite_normal_survives (N : Subgroup G.{v}) [N.Normal] (hN : IsClosed (N : Set G.{v}))
    (hn : ¬ NilpotentByCompact (G.{v} ⧸ N)) :
    ∃ M : Subgroup (G.{v} ⧸ N), M.Normal ∧ Finite M ∧ M ≠ ⊥ := by
  classical
  have hb : ∃ i, ¬ block i ≤ N := by
    by_contra! h
    exact hn (quotient_nil_of_blocks N hN h)
  obtain ⟨i, hi⟩ := hb
  let q := QuotientGroup.mk' N
  let M := (block i).map q
  refine ⟨M, Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N), ?_, ?_⟩
  · have he : M = (q.comp (singleHom i)).range := by rw [MonoidHom.range_comp]
    rw [he]
    exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  · intro hM
    apply hi
    intro x hx
    have hq : q x ∈ M := ⟨x,hx,rfl⟩
    rw [hM, Subgroup.mem_bot] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq

end OMA.MoAux

open OMA.MoAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211501.main) := by
  intro h
  obtain ⟨N, hN, hNc, hn, hm⟩ := h G genG notNPC
  let : N.Normal := hN
  letI := hNc
  obtain ⟨M, hM, hfin, hmne⟩ := finite_normal_survives N hNc hn
  let : M.Normal := hM
  let : Finite M := hfin
  have hMc : IsClosed (↑M : Set (G ⧸ N)) := (Set.toFinite _).isClosed
  exact hn (npc_finite M (hm M hM hMc hmne))
