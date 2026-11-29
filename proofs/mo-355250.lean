import OMAStatements.S_mo_355250
import Mathlib


namespace OMA.P355250

/-- The algebra Q<x,y>/(x^2, y^2, yx - 2xy) with basis 1, x, y, z = xy. -/
structure QA where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

lemma ext4 {p q : QA} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) (hd : p.d = q.d) :
    p = q := by
  cases p
  cases q
  congr

instance : Add QA := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Mul QA := ⟨fun p q => ⟨p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.c * q.a,
  p.a * q.d + p.d * q.a + p.b * q.c + 2 * p.c * q.b⟩⟩
instance : Neg QA := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Sub QA := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩⟩
instance : Zero QA := ⟨⟨0, 0, 0, 0⟩⟩
instance : One QA := ⟨⟨1, 0, 0, 0⟩⟩
instance : SMul ℚ QA := ⟨fun r p => ⟨r * p.a, r * p.b, r * p.c, r * p.d⟩⟩

@[simp] lemma add_a (p q : QA) : (p + q).a = p.a + q.a := rfl
@[simp] lemma add_b (p q : QA) : (p + q).b = p.b + q.b := rfl
@[simp] lemma add_c (p q : QA) : (p + q).c = p.c + q.c := rfl
@[simp] lemma add_d (p q : QA) : (p + q).d = p.d + q.d := rfl
@[simp] lemma mul_a (p q : QA) : (p * q).a = p.a * q.a := rfl
@[simp] lemma mul_b (p q : QA) : (p * q).b = p.a * q.b + p.b * q.a := rfl
@[simp] lemma mul_c (p q : QA) : (p * q).c = p.a * q.c + p.c * q.a := rfl
@[simp] lemma mul_d (p q : QA) : (p * q).d = p.a * q.d + p.d * q.a + p.b * q.c + 2 * p.c * q.b :=
  rfl
@[simp] lemma neg_a (p : QA) : (-p).a = -p.a := rfl
@[simp] lemma neg_b (p : QA) : (-p).b = -p.b := rfl
@[simp] lemma neg_c (p : QA) : (-p).c = -p.c := rfl
@[simp] lemma neg_d (p : QA) : (-p).d = -p.d := rfl
@[simp] lemma sub_a (p q : QA) : (p - q).a = p.a - q.a := rfl
@[simp] lemma sub_b (p q : QA) : (p - q).b = p.b - q.b := rfl
@[simp] lemma sub_c (p q : QA) : (p - q).c = p.c - q.c := rfl
@[simp] lemma sub_d (p q : QA) : (p - q).d = p.d - q.d := rfl
@[simp] lemma zero_a : (0 : QA).a = 0 := rfl
@[simp] lemma zero_b : (0 : QA).b = 0 := rfl
@[simp] lemma zero_c : (0 : QA).c = 0 := rfl
@[simp] lemma zero_d : (0 : QA).d = 0 := rfl
@[simp] lemma one_a : (1 : QA).a = 1 := rfl
@[simp] lemma one_b : (1 : QA).b = 0 := rfl
@[simp] lemma one_c : (1 : QA).c = 0 := rfl
@[simp] lemma one_d : (1 : QA).d = 0 := rfl
@[simp] lemma smul_a (r : ℚ) (p : QA) : (r • p).a = r * p.a := rfl
@[simp] lemma smul_b (r : ℚ) (p : QA) : (r • p).b = r * p.b := rfl
@[simp] lemma smul_c (r : ℚ) (p : QA) : (r • p).c = r * p.c := rfl
@[simp] lemma smul_d (r : ℚ) (p : QA) : (r • p).d = r * p.d := rfl

def nsm (n : ℕ) (p : QA) : QA := ⟨n * p.a, n * p.b, n * p.c, n * p.d⟩
def zsm (n : ℤ) (p : QA) : QA := ⟨n * p.a, n * p.b, n * p.c, n * p.d⟩
def nc (n : ℕ) : QA := ⟨n, 0, 0, 0⟩
def ic (n : ℤ) : QA := ⟨n, 0, 0, 0⟩

instance instRing : Ring QA where
  add_assoc p q r := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  zero_add p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  add_zero p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  nsmul := nsm
  nsmul_zero p := by show nsm 0 p = 0; refine ext4 ?_ ?_ ?_ ?_ <;> simp [nsm]
  nsmul_succ n p := by show nsm (n + 1) p = nsm n p + p; refine ext4 ?_ ?_ ?_ ?_ <;> simp [nsm] <;> ring
  add_comm p q := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  left_distrib p q r := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  right_distrib p q r := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  zero_mul p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  mul_zero p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  mul_assoc p q r := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  one_mul p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  mul_one p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  sub_eq_add_neg p q := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  zsmul := zsm
  zsmul_zero' p := by show zsm 0 p = 0; refine ext4 ?_ ?_ ?_ ?_ <;> simp [zsm]
  zsmul_succ' n p := by
    show zsm (n.succ : ℤ) p = zsm n p + p; refine ext4 ?_ ?_ ?_ ?_ <;> simp [zsm] <;> ring
  zsmul_neg' n p := by
    show zsm (Int.negSucc n) p = -zsm (n.succ : ℤ) p; refine ext4 ?_ ?_ ?_ ?_ <;> simp [zsm, Int.negSucc_eq] <;> ring
  neg_add_cancel p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  natCast := nc
  natCast_zero := by show nc 0 = 0; refine ext4 ?_ ?_ ?_ ?_ <;> simp [nc]
  natCast_succ n := by show nc (n + 1) = nc n + 1; refine ext4 ?_ ?_ ?_ ?_ <;> simp [nc]
  intCast := ic
  intCast_ofNat n := by show ic n = nc n; refine ext4 ?_ ?_ ?_ ?_ <;> simp [ic, nc]
  intCast_negSucc n := by
    show ic (Int.negSucc n) = -nc (n + 1); refine ext4 ?_ ?_ ?_ ?_ <;> simp [ic, nc, Int.negSucc_eq]

instance instModule : Module ℚ QA where
  one_smul p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  mul_smul r s p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  smul_zero r := by refine ext4 ?_ ?_ ?_ ?_ <;> simp
  smul_add r p q := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  add_smul r s p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring
  zero_smul p := by refine ext4 ?_ ?_ ?_ ?_ <;> simp

instance instAlgebra : Algebra ℚ QA :=
  Algebra.ofModule (fun r p q => by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring) (fun r p q => by refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> ring)

/-- Coordinates. -/
def coords : QA ≃ₗ[ℚ] ℚ × ℚ × ℚ × ℚ where
  toFun p := (p.a, p.b, p.c, p.d)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℚ QA := LinearEquiv.finiteDimensional coords.symm

def X : QA := ⟨0, 1, 0, 0⟩
def Y : QA := ⟨0, 0, 1, 0⟩
def Z : QA := ⟨0, 0, 0, 1⟩

lemma smul_def (r : QAᵐᵒᵖ) (a : QA) : r • a = a * r.unop := rfl

lemma Z_mul (a : QA) : Z * a = a.a • Z := by
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [Z]

lemma exists_mul_eq_Z (a : QA) (ha : a ≠ 0) : ∃ r : QA, a * r = Z := by
  by_cases h1 : a.a = 0
  · by_cases h2 : a.b = 0
    · by_cases h3 : a.c = 0
      · have h4 : a.d ≠ 0 := fun h4 => ha (ext4 h1 h2 h3 h4)
        refine ⟨⟨1 / a.d, 0, 0, 0⟩, ?_⟩
        refine ext4 ?_ ?_ ?_ ?_ <;> simp [Z, h1, h2, h3, h4]
      · refine ⟨⟨0, 1 / (2 * a.c), 0, 0⟩, ?_⟩
        refine ext4 ?_ ?_ ?_ ?_ <;> simp [Z, h1, h2]
        field_simp
    · refine ⟨⟨0, 0, 1 / a.b, 0⟩, ?_⟩
      refine ext4 ?_ ?_ ?_ ?_ <;> simp [Z, h1, h2]
  · refine ⟨⟨0, 0, 0, 1 / a.a⟩, ?_⟩
    refine ext4 ?_ ?_ ?_ ?_ <;> simp [Z, h1]

lemma exists_mul_eq_one (a : QA) (ha : a.a ≠ 0) : ∃ r : QA, a * r = 1 :=
  ⟨⟨1 / a.a, -a.b / a.a ^ 2, -a.c / a.a ^ 2, -a.d / a.a ^ 2 + 3 * a.b * a.c / a.a ^ 3⟩, by
    refine ext4 ?_ ?_ ?_ ?_ <;> simp <;> field_simp <;> ring⟩

section generic

variable {M : Type*} [AddCommGroup M] [Module QAᵐᵒᵖ M] (g : QA ≃ₗ[QAᵐᵒᵖ] M)

lemma gmul (a r : QA) : g (a * r) = MulOpposite.op r • g a := by
  rw [← map_smul]; rfl

lemma Z_mem (N : Submodule QAᵐᵒᵖ M) (hN : N ≠ ⊥) : g Z ∈ N := by
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have ha : g.symm n ≠ 0 := by simpa using hn0
  obtain ⟨r, hr⟩ := exists_mul_eq_Z _ ha
  have := N.smul_mem (MulOpposite.op r) hn
  rwa [← g.apply_symm_apply n, ← gmul, hr] at this

lemma eq_top_of (N : Submodule QAᵐᵒᵖ M) (n : M) (hn : n ∈ N) (ha : (g.symm n).a ≠ 0) :
    N = ⊤ := by
  obtain ⟨r, hr⟩ := exists_mul_eq_one _ ha
  have h1 : g 1 ∈ N := by
    have := N.smul_mem (MulOpposite.op r) hn
    rwa [← g.apply_symm_apply n, ← gmul, hr] at this
  rw [eq_top_iff]
  intro m _
  have := N.smul_mem (MulOpposite.op (g.symm m)) h1
  rwa [← gmul, one_mul, g.apply_symm_apply] at this

/-- Left multiplication by `Z`, a map of right modules. -/
def lZ : QA →ₗ[QAᵐᵒᵖ] QA where
  toFun a := Z * a
  map_add' := mul_add Z
  map_smul' r a := by simp only [smul_def, RingHom.id_apply, mul_assoc]

/-- The endomorphism of `M` corresponding to left multiplication by `Z`. -/
def phi : M →ₗ[QAᵐᵒᵖ] M := g.toLinearMap ∘ₗ lZ ∘ₗ g.symm.toLinearMap

lemma phi_apply (m : M) : phi g m = g (Z * g.symm m) := rfl

lemma mem_ker_phi (n : M) : n ∈ LinearMap.ker (phi g) ↔ (g.symm n).a = 0 := by
  rw [LinearMap.mem_ker, phi_apply, LinearEquiv.map_eq_zero_iff, Z_mul]
  constructor
  · intro h
    have := congrArg QA.d h
    simpa [Z] using this
  · intro h
    rw [h, zero_smul]

lemma isCoatom_ker : IsCoatom (LinearMap.ker (phi g)) := by
  constructor
  · intro h
    have : g 1 ∈ LinearMap.ker (phi g) := h ▸ Submodule.mem_top
    rw [mem_ker_phi] at this
    simp at this
  · intro N hN
    obtain ⟨n, hnN, hnk⟩ := SetLike.exists_of_lt hN
    exact eq_top_of g N n hnN (by rwa [mem_ker_phi] at hnk)

lemma coatom_eq (N : Submodule QAᵐᵒᵖ M) (hN : IsCoatom N) : N = LinearMap.ker (phi g) := by
  have hle : N ≤ LinearMap.ker (phi g) := by
    intro n hn
    rw [mem_ker_phi]
    by_contra h
    exact hN.1 (eq_top_of g N n hn h)
  exact (((hN.le_iff).1 hle).resolve_left (isCoatom_ker g).1).symm

lemma jacobson_eq : Module.jacobson QAᵐᵒᵖ M = LinearMap.ker (phi g) := by
  have : {m : Submodule QAᵐᵒᵖ M | IsCoatom m} = {LinearMap.ker (phi g)} :=
    Set.ext fun N => ⟨coatom_eq g N, fun h => h ▸ isCoatom_ker g⟩
  rw [Module.jacobson, this, sInf_singleton]

lemma range_le (N : Submodule QAᵐᵒᵖ M) (hN : N ≠ ⊥) : LinearMap.range (phi g) ≤ N := by
  rintro _ ⟨m, rfl⟩
  have := N.smul_mem (MulOpposite.op (g.symm m)) (Z_mem g N hN)
  rwa [← gmul] at this

lemma range_ne_bot : LinearMap.range (phi g) ≠ ⊥ := by
  intro h
  have hm : g Z ∈ LinearMap.range (phi g) := ⟨g 1, by simp [phi_apply]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  have := congrArg QA.d hm
  simp [Z] at this

lemma isAtom_range : IsAtom (LinearMap.range (phi g)) :=
  ⟨range_ne_bot g, fun b hb => by
    by_contra h
    exact (not_le_of_gt hb) (range_le g b h)⟩

lemma atom_eq (N : Submodule QAᵐᵒᵖ M) (hN : IsAtom N) : N = LinearMap.range (phi g) :=
  (((hN.le_iff).1 (range_le g N hN.1)).resolve_left (range_ne_bot g)).symm

lemma socle_eq : OMA.S_mo_355250.socle QAᵐᵒᵖ M = LinearMap.range (phi g) := by
  have : {N : Submodule QAᵐᵒᵖ M | IsSimpleModule QAᵐᵒᵖ N} = {LinearMap.range (phi g)} :=
    Set.ext fun N => by
      show IsSimpleModule QAᵐᵒᵖ N ↔ N = LinearMap.range (phi g)
      rw [isSimpleModule_iff_isAtom]
      exact ⟨atom_eq g N, fun h => h ▸ isAtom_range g⟩
  rw [OMA.S_mo_355250.socle, this, sSup_singleton]

lemma top_iso_soc (g : QA ≃ₗ[QAᵐᵒᵖ] M) : Nonempty ((M ⧸ Module.jacobson QAᵐᵒᵖ M) ≃ₗ[QAᵐᵒᵖ]
    OMA.S_mo_355250.socle QAᵐᵒᵖ M) := by
  rw [jacobson_eq g, socle_eq g]
  exact ⟨(phi g).quotKerEquivRange⟩

end generic

lemma idem_eq_one (e : QA) (he : IsIdempotentElem e) (h0 : e ≠ 0) : e = 1 := by
  have ha := congrArg QA.a he
  have hb := congrArg QA.b he
  have hc := congrArg QA.c he
  have hd := congrArg QA.d he
  simp only [mul_a, mul_b, mul_c, mul_d] at ha hb hc hd
  have h01 : e.a = 0 ∨ e.a = 1 := by
    have : e.a * (e.a - 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases h01 with h | h
  · exfalso
    apply h0
    rw [h] at hb hc hd
    have hb' : e.b = 0 := by linarith
    have hc' : e.c = 0 := by linarith
    rw [hb', hc'] at hd
    have hd' : e.d = 0 := by linarith
    exact ext4 h hb' hc' hd'
  · rw [h] at hb hc hd
    have hb' : e.b = 0 := by linarith
    have hc' : e.c = 0 := by linarith
    rw [hb', hc'] at hd
    have hd' : e.d = 0 := by linarith
    exact ext4 h hb' hc' hd'

lemma ws : OMA.S_mo_355250.IsWeaklySymmetric QA := by
  intro e he
  obtain rfl := idem_eq_one e he.1 he.2.1
  have htop : (⊤ : Submodule QAᵐᵒᵖ QA) = OMA.S_mo_355250.rightIdeal (1 : QA) := by
    symm
    rw [eq_top_iff]
    intro a _
    rw [Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op a, by rw [smul_def, one_mul, MulOpposite.unop_op]⟩
  exact top_iso_soc (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ htop))

/-- The coordinate of `Z = xy`. -/
def f0 : QA →ₗ[ℚ] ℚ where
  toFun p := p.d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma f0_trace : OMA.S_mo_355250.IsTrace f0 := by
  intro I hI
  by_contra h
  have := hI _ (Z_mem (LinearEquiv.refl _ _) I h)
  simp [f0, Z] at this

lemma trace_Z (f : QA →ₗ[ℚ] ℚ) (hf : OMA.S_mo_355250.IsTrace f) : f Z ≠ 0 := by
  intro hZ
  have hbot := hf (Submodule.span QAᵐᵒᵖ {Z}) (by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [smul_def, Z_mul, map_smul, hZ, smul_zero])
  have hZmem : Z ∈ Submodule.span QAᵐᵒᵖ {Z} := Submodule.mem_span_singleton_self Z
  rw [hbot, Submodule.mem_bot] at hZmem
  have := congrArg QA.d hZmem
  simp [Z] at this

end OMA.P355250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355250.main) := by
  intro h
  obtain ⟨f, hf, hs⟩ := h ℚ OMA.P355250.QA ⟨OMA.P355250.f0, OMA.P355250.f0_trace⟩
    OMA.P355250.ws
  obtain ⟨s, hs0, hfs⟩ := hs (OMA.P355250.X + OMA.P355250.Y)
    (OMA.P355250.X - OMA.P355250.Y - OMA.P355250.Y)
  have h1 : (OMA.P355250.X + OMA.P355250.Y) * (OMA.P355250.X - OMA.P355250.Y - OMA.P355250.Y)
      = 0 := by
    refine OMA.P355250.ext4 ?_ ?_ ?_ ?_ <;> simp [OMA.P355250.X, OMA.P355250.Y]
    norm_num
  have h2 : (OMA.P355250.X - OMA.P355250.Y - OMA.P355250.Y) * (OMA.P355250.X + OMA.P355250.Y)
      = (-3 : ℚ) • OMA.P355250.Z := by
    refine OMA.P355250.ext4 ?_ ?_ ?_ ?_ <;> simp [OMA.P355250.X, OMA.P355250.Y, OMA.P355250.Z]
    norm_num
  rw [h1, h2, map_zero, map_smul, smul_eq_mul] at hfs
  have hZ := OMA.P355250.trace_Z f hf
  have hne : s * (-3 * f OMA.P355250.Z) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero (by norm_num) hZ)
  exact hne hfs.symm
