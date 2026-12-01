import OMAStatements.S_mo_314606

namespace OMA_S_mo_314606_Proof

section Baer

universe u
variable {G : Type u} [Group G]

private lemma bracket_eq (x y : G) : commutatorElement.bracket x y = x * y * x⁻¹ * y⁻¹ := rfl

private lemma comm_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) : g * z = z * g :=
  Subgroup.mem_center_iff.mp hz g

private lemma bracket_swap (x y : G) :
    commutatorElement.bracket y x = (commutatorElement.bracket x y)⁻¹ := by
  simp [bracket_eq, mul_assoc]

private lemma bracket_center_left {c : G} (hc : c ∈ Subgroup.center G) (y : G) :
    commutatorElement.bracket c y = 1 := by
  rw [bracket_eq, ← comm_center hc y]; group

private lemma bracket_center_right (x : G) {c : G} (hc : c ∈ Subgroup.center G) :
    commutatorElement.bracket x c = 1 := by
  rw [bracket_eq, comm_center hc x]; group

private lemma bracket_mul_left (hZ : ∀ x y : G, commutatorElement.bracket x y ∈ Subgroup.center G)
    (x y z : G) :
    commutatorElement.bracket (x * y) z =
      commutatorElement.bracket x z * commutatorElement.bracket y z := by
  have hyz : y * z * y⁻¹ = commutatorElement.bracket y z * z := by rw [bracket_eq]; group
  calc commutatorElement.bracket (x * y) z
      = x * (y * z * y⁻¹) * x⁻¹ * z⁻¹ := by simp [bracket_eq, mul_assoc]
    _ = x * (commutatorElement.bracket y z * z) * x⁻¹ * z⁻¹ := by rw [hyz]
    _ = commutatorElement.bracket y z * commutatorElement.bracket x z := by
        rw [← mul_assoc x, comm_center (hZ y z) x, bracket_eq]; group
    _ = commutatorElement.bracket x z * commutatorElement.bracket y z := comm_center (hZ x z) _

private lemma bracket_mul_right (hZ : ∀ x y : G, commutatorElement.bracket x y ∈ Subgroup.center G)
    (x y z : G) :
    commutatorElement.bracket x (y * z) =
      commutatorElement.bracket x y * commutatorElement.bracket x z := by
  rw [bracket_swap (y * z) x, bracket_mul_left hZ y z x, mul_inv_rev,
    ← bracket_swap y x, ← bracket_swap z x]
  exact comm_center (hZ x y) _

private structure Baer (G : Type u) where val : G

private lemma hasBaerLog_of_class_two
    (hZ : ∀ x y : G, commutatorElement.bracket x y ∈ Subgroup.center G)
    (h2 : Function.Bijective (fun c : Subgroup.center G => c ^ 2)) :
    OMA.S_mo_314606.HasBaerLog G := by
  let sqEquiv : Subgroup.center G ≃ Subgroup.center G := Equiv.ofBijective _ h2
  let half : Subgroup.center G → Subgroup.center G := sqEquiv.symm
  have half_sq : ∀ c : Subgroup.center G, (half c) ^ 2 = c := sqEquiv.apply_symm_apply
  have sq_half : ∀ c : Subgroup.center G, half (c ^ 2) = c := sqEquiv.symm_apply_apply
  have half_mul : ∀ a b : Subgroup.center G, half (a * b) = half a * half b := fun a b => by
    apply sqEquiv.injective; change (half (a * b)) ^ 2 = (half a * half b) ^ 2
    have hc : Commute (half a) (half b) := Subtype.ext (comm_center (half b).2 (half a))
    rw [half_sq, hc.mul_pow, half_sq, half_sq]
  have half_one : half 1 = 1 := by
    apply sqEquiv.injective; change (half 1) ^ 2 = (1 : Subgroup.center G) ^ 2
    rw [half_sq, one_pow]
  have half_inv : ∀ a : Subgroup.center G, half a⁻¹ = (half a)⁻¹ := fun a => by
    apply sqEquiv.injective; change (half a⁻¹) ^ 2 = (half a)⁻¹ ^ 2
    rw [half_sq, inv_pow, half_sq]
  let h : G → G → G := fun x y => (half ⟨commutatorElement.bracket x y, hZ x y⟩ : G)
  have h_mem : ∀ x y : G, h x y ∈ Subgroup.center G := fun x y =>
    (half ⟨commutatorElement.bracket x y, hZ x y⟩).2
  have h_sq : ∀ x y : G, (h x y) ^ 2 = commutatorElement.bracket x y := fun x y =>
    congrArg Subtype.val (half_sq ⟨commutatorElement.bracket x y, hZ x y⟩)
  have h_eq_of_sq : ∀ (x y : G) (c : Subgroup.center G),
      (c : G) ^ 2 = commutatorElement.bracket x y → (c : G) = h x y := fun x y c hc => by
    have := congrArg half (Subtype.ext hc : c ^ 2 = ⟨commutatorElement.bracket x y, hZ x y⟩)
    rw [sq_half] at this; exact congrArg Subtype.val this
  have h_eq_one : ∀ x y : G, commutatorElement.bracket x y = 1 → h x y = 1 := fun x y hxy => by
    have : half ⟨commutatorElement.bracket x y, hZ x y⟩ = 1 := by
      rw [show (⟨commutatorElement.bracket x y, hZ x y⟩ : Subgroup.center G) = 1 from
        Subtype.ext hxy, half_one]
    exact congrArg Subtype.val this
  have h_swap : ∀ x y : G, h y x = (h x y)⁻¹ := fun x y => by
    have : half ⟨commutatorElement.bracket y x, hZ y x⟩ =
        (half ⟨commutatorElement.bracket x y, hZ x y⟩)⁻¹ := by
      rw [show (⟨commutatorElement.bracket y x, hZ y x⟩ : Subgroup.center G) =
        ⟨commutatorElement.bracket x y, hZ x y⟩⁻¹ from Subtype.ext (bracket_swap x y), half_inv]
    exact congrArg Subtype.val this
  have h_mul_left : ∀ x y z : G, h (x * y) z = h x z * h y z := fun x y z => by
    have : half ⟨commutatorElement.bracket (x * y) z, hZ (x * y) z⟩ =
        half ⟨commutatorElement.bracket x z, hZ x z⟩ *
          half ⟨commutatorElement.bracket y z, hZ y z⟩ := by
      rw [show (⟨commutatorElement.bracket (x * y) z, hZ (x * y) z⟩ : Subgroup.center G) =
        ⟨commutatorElement.bracket x z, hZ x z⟩ * ⟨commutatorElement.bracket y z, hZ y z⟩ from
          Subtype.ext (bracket_mul_left hZ x y z), half_mul]
    exact congrArg Subtype.val this
  have h_mul_right : ∀ x y z : G, h x (y * z) = h x y * h x z := fun x y z => by
    have : half ⟨commutatorElement.bracket x (y * z), hZ x (y * z)⟩ =
        half ⟨commutatorElement.bracket x y, hZ x y⟩ *
          half ⟨commutatorElement.bracket x z, hZ x z⟩ := by
      rw [show (⟨commutatorElement.bracket x (y * z), hZ x (y * z)⟩ : Subgroup.center G) =
        ⟨commutatorElement.bracket x y, hZ x y⟩ * ⟨commutatorElement.bracket x z, hZ x z⟩ from
          Subtype.ext (bracket_mul_right hZ x y z), half_mul]
    exact congrArg Subtype.val this
  let _ : Add (Baer G) := ⟨fun a b => ⟨a.val * b.val * (h a.val b.val)⁻¹⟩⟩
  let _ : Zero (Baer G) := ⟨⟨1⟩⟩
  let _ : Neg (Baer G) := ⟨fun a => ⟨a.val⁻¹⟩⟩
  let _ : Bracket (Baer G) (Baer G) := ⟨fun a b => ⟨commutatorElement.bracket a.val b.val⟩⟩
  let _ : AddCommGroup (Baer G) :=
    { add := (· + ·), zero := 0, neg := Neg.neg, nsmul := nsmulRec, zsmul := zsmulRec
      add_assoc := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ => by
        apply congrArg Baer.mk
        change x * y * (h x y)⁻¹ * z * (h (x * y * (h x y)⁻¹) z)⁻¹ =
          x * (y * z * (h y z)⁻¹) * (h x (y * z * (h y z)⁻¹))⁻¹
        have h1 : h (x * y * (h x y)⁻¹) z = h x z * h y z := by
          rw [h_mul_left, h_mul_left,
            h_eq_one _ _ (bracket_center_left (Subgroup.inv_mem _ (h_mem x y)) z), mul_one]
        have h2 : h x (y * z * (h y z)⁻¹) = h x y * h x z := by
          rw [h_mul_right, h_mul_right,
            h_eq_one _ _ (bracket_center_right x (Subgroup.inv_mem _ (h_mem y z))), mul_one]
        rw [h1, h2, mul_inv_rev, mul_inv_rev]
        have hc1 := comm_center (Subgroup.inv_mem _ (h_mem x y)) z
        have hc3 := comm_center (Subgroup.inv_mem _ (h_mem x y)) (h y z)⁻¹
        have hc4 := comm_center (Subgroup.inv_mem _ (h_mem x y)) (h x z)⁻¹
        calc x * y * (h x y)⁻¹ * z * ((h y z)⁻¹ * (h x z)⁻¹)
            = x * y * ((h x y)⁻¹ * z) * (h y z)⁻¹ * (h x z)⁻¹ := by group
          _ = x * y * (z * (h x y)⁻¹) * (h y z)⁻¹ * (h x z)⁻¹ := by rw [← hc1]
          _ = x * (y * z) * ((h x y)⁻¹ * (h y z)⁻¹) * (h x z)⁻¹ := by group
          _ = x * (y * z) * ((h y z)⁻¹ * (h x y)⁻¹) * (h x z)⁻¹ := by rw [← hc3]
          _ = x * (y * z * (h y z)⁻¹) * ((h x y)⁻¹ * (h x z)⁻¹) := by group
          _ = x * (y * z * (h y z)⁻¹) * ((h x z)⁻¹ * (h x y)⁻¹) := by rw [← hc4]
      zero_add := fun ⟨x⟩ => by
        apply congrArg Baer.mk; change 1 * x * (h 1 x)⁻¹ = x
        rw [h_eq_one 1 x (by simp [bracket_eq])]; group
      add_zero := fun ⟨x⟩ => by
        apply congrArg Baer.mk; change x * 1 * (h x 1)⁻¹ = x
        rw [h_eq_one x 1 (by simp [bracket_eq])]; group
      neg_add_cancel := fun ⟨x⟩ => by
        apply congrArg Baer.mk; change x⁻¹ * x * (h x⁻¹ x)⁻¹ = 1
        rw [h_eq_one x⁻¹ x (by simp [bracket_eq])]; group
      add_comm := fun ⟨x⟩ ⟨y⟩ => by
        apply congrArg Baer.mk; change x * y * (h x y)⁻¹ = y * x * (h y x)⁻¹
        have hxy : x * y = y * x * commutatorElement.bracket x y := by
          rw [comm_center (hZ x y) (y * x), bracket_eq]; group
        rw [h_swap x y, inv_inv, hxy, ← h_sq x y, sq]; group }
  let _ : LieRing (Baer G) :=
    { add_lie := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ => by
        apply congrArg Baer.mk
        change commutatorElement.bracket (x * y * (h x y)⁻¹) z =
          commutatorElement.bracket x z * commutatorElement.bracket y z *
            (h (commutatorElement.bracket x z) (commutatorElement.bracket y z))⁻¹
        rw [bracket_mul_left hZ, bracket_mul_left hZ,
          bracket_center_left (Subgroup.inv_mem _ (h_mem x y)),
          h_eq_one _ _ (bracket_center_left (hZ x z) _), mul_one, inv_one, mul_one]
      lie_add := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ => by
        apply congrArg Baer.mk
        change commutatorElement.bracket x (y * z * (h y z)⁻¹) =
          commutatorElement.bracket x y * commutatorElement.bracket x z *
            (h (commutatorElement.bracket x y) (commutatorElement.bracket x z))⁻¹
        rw [bracket_mul_right hZ, bracket_mul_right hZ,
          bracket_center_right x (Subgroup.inv_mem _ (h_mem y z)),
          h_eq_one _ _ (bracket_center_left (hZ x y) _), mul_one, inv_one, mul_one]
      lie_self := fun ⟨x⟩ => by apply congrArg Baer.mk; simp
      leibniz_lie := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ => by
        apply congrArg Baer.mk
        change commutatorElement.bracket x (commutatorElement.bracket y z) =
          commutatorElement.bracket (commutatorElement.bracket x y) z *
            commutatorElement.bracket y (commutatorElement.bracket x z) *
            (h (commutatorElement.bracket (commutatorElement.bracket x y) z)
               (commutatorElement.bracket y (commutatorElement.bracket x z)))⁻¹
        rw [bracket_center_right x (hZ y z), bracket_center_left (hZ x y) z,
          bracket_center_right y (hZ x z), h_eq_one 1 1 (by simp)]; group }
  refine ⟨Baer G, inferInstance, ⟨Baer.mk, Baer.val, fun _ => rfl, fun _ => rfl⟩, rfl,
    fun _ _ => rfl, fun x y c hc => ?_⟩
  apply congrArg Baer.mk
  change x * y = (x * y * (h x y)⁻¹) * (c : G) * (h (x * y * (h x y)⁻¹) (c : G))⁻¹
  rw [h_eq_one _ _ (bracket_center_right _ c.2), inv_one, mul_one, h_eq_of_sq x y c hc]; group

end Baer

section InfAut

universe v w
variable {k : Type v} {A : Type w} [CommRing k] [CommRing A] [Algebra k A]

private def expAlgHom (D : Derivation k A A) : DualNumber A →ₐ[k] DualNumber A where
  toFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd + D z.fst)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' z w := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, D.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' z w := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_add, map_add, zero_add]; ring
  commutes' r := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        add_eq_left]
      rw [Algebra.algebraMap_eq_smul_one]; simp

private lemma expAlgHom_add (D E : Derivation k A A) :
    expAlgHom (D + E) = (expAlgHom D).comp (expAlgHom E) := by
  ext z <;> simp [expAlgHom, add_comm]

private lemma expAlgHom_zero : expAlgHom (0 : Derivation k A A) = AlgHom.id k (DualNumber A) := by
  ext z <;> simp [expAlgHom]

private def expAlgEquiv (D : Derivation k A A) : DualNumber A ≃ₐ[k] DualNumber A :=
  AlgEquiv.ofAlgHom (expAlgHom D) (expAlgHom (-D))
    (by rw [← expAlgHom_add, add_neg_cancel, expAlgHom_zero])
    (by rw [← expAlgHom_add, neg_add_cancel, expAlgHom_zero])

private lemma expAlgEquiv_apply (D : Derivation k A A) (z : DualNumber A) :
    expAlgEquiv D z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd + D z.fst) := rfl

private def expInfAut (D : Derivation k A A) : OMA.S_mo_314606.InfAut k A :=
  ⟨expAlgEquiv D,
    ⟨by apply TrivSqZeroExt.ext
        · rw [expAlgEquiv_apply]; simp
        · rw [expAlgEquiv_apply]
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          change (TrivSqZeroExt.inr (1 : A)).snd + D (TrivSqZeroExt.inr (1 : A)).fst =
            (TrivSqZeroExt.inr (1 : A)).snd
          simp,
     fun z => by rw [expAlgEquiv_apply]; simp⟩⟩

private def logDeriv (f : OMA.S_mo_314606.InfAut k A) : Derivation k A A :=
  let g : DualNumber A ≃ₐ[k] DualNumber A := f.1
  have hf_fst : ∀ z, (g z).fst = z.fst := f.2.2
  { toFun := fun a => (g (TrivSqZeroExt.inl a)).snd
    map_add' := fun a b => by rw [TrivSqZeroExt.inl_add, map_add, TrivSqZeroExt.snd_add]
    map_smul' := fun r a => by
      have hsmul : TrivSqZeroExt.inl (r • a) = r • TrivSqZeroExt.inl (M := A) a := by
        apply TrivSqZeroExt.ext <;> simp
      rw [hsmul, map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply]
    map_one_eq_zero' := by
      change (g (TrivSqZeroExt.inl 1)).snd = 0
      rw [TrivSqZeroExt.inl_one, map_one, TrivSqZeroExt.snd_one]
    leibniz' := fun a b => by
      change (g (TrivSqZeroExt.inl (a * b))).snd =
        a • (g (TrivSqZeroExt.inl b)).snd + b • (g (TrivSqZeroExt.inl a)).snd
      rw [TrivSqZeroExt.inl_mul, map_mul, TrivSqZeroExt.snd_mul,
        hf_fst (TrivSqZeroExt.inl a), hf_fst (TrivSqZeroExt.inl b),
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl]
      simp only [smul_eq_mul, op_smul_eq_mul]; ring }

private lemma exists_exp_infAut :
    ∃ exp : Derivation k A A ≃ OMA.S_mo_314606.InfAut k A,
      (∀ (D : Derivation k A A) (z : DualNumber A), ((exp D).val z).snd = z.snd + D z.fst) ∧
      ∀ D E, (exp (D + E)).val = (exp D).val * (exp E).val := by
  let exp : Derivation k A A ≃ OMA.S_mo_314606.InfAut k A :=
    { toFun := expInfAut, invFun := logDeriv
      left_inv := fun D => by
        ext a; change (expAlgEquiv D (TrivSqZeroExt.inl a)).snd = D a
        rw [expAlgEquiv_apply]; simp
      right_inv := fun ⟨f, hf_eps, hf_fst⟩ => by
        apply Subtype.ext; apply AlgEquiv.ext; intro z; apply TrivSqZeroExt.ext
        · change (expAlgEquiv (logDeriv ⟨f, hf_eps, hf_fst⟩) z).fst = (f z).fst
          rw [expAlgEquiv_apply, hf_fst z]; simp
        · have hz : z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * DualNumber.eps := by
            apply TrivSqZeroExt.ext
            · change z.fst = (TrivSqZeroExt.inl z.fst +
                TrivSqZeroExt.inl z.snd * (TrivSqZeroExt.inr 1 : DualNumber A)).fst; simp
            · change z.snd = (TrivSqZeroExt.inl z.fst +
                TrivSqZeroExt.inl z.snd * (TrivSqZeroExt.inr 1 : DualNumber A)).snd; simp
          have hfz : f z = f (TrivSqZeroExt.inl z.fst) +
              f (TrivSqZeroExt.inl z.snd) * DualNumber.eps := by
            conv_lhs => rw [hz]; rw [map_add, map_mul, hf_eps]
          change (expAlgEquiv (logDeriv ⟨f, hf_eps, hf_fst⟩) z).snd = (f z).snd
          rw [expAlgEquiv_apply, hfz]
          change (TrivSqZeroExt.inl z.fst +
              TrivSqZeroExt.inr (z.snd + (f (TrivSqZeroExt.inl z.fst)).snd)).snd =
            (f (TrivSqZeroExt.inl z.fst) +
              f (TrivSqZeroExt.inl z.snd) * (TrivSqZeroExt.inr 1 : DualNumber A)).snd
          simp [hf_fst (TrivSqZeroExt.inl z.snd), add_comm] }
  refine ⟨exp, fun D z => by
    change (expAlgEquiv D z).snd = z.snd + D z.fst; rw [expAlgEquiv_apply]; simp, fun D E => ?_⟩
  apply AlgEquiv.ext; intro z; apply TrivSqZeroExt.ext
  · change (expAlgEquiv (D + E) z).fst = (expAlgEquiv D (expAlgEquiv E z)).fst
    rw [expAlgEquiv_apply, expAlgEquiv_apply, expAlgEquiv_apply]; simp
  · change (expAlgEquiv (D + E) z).snd = (expAlgEquiv D (expAlgEquiv E z)).snd
    rw [expAlgEquiv_apply, expAlgEquiv_apply, expAlgEquiv_apply]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      zero_add, add_zero, Derivation.add_apply]; ring

end InfAut

end OMA_S_mo_314606_Proof

theorem OMA.solution : type_of% @OMA.S_mo_314606.main :=
  ⟨fun _ _ hZ h2 => OMA_S_mo_314606_Proof.hasBaerLog_of_class_two hZ h2,
   fun _ _ _ _ _ => OMA_S_mo_314606_Proof.exists_exp_infAut⟩
