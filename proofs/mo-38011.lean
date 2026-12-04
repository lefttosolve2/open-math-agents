import OMAStatements.S_mo_38011

namespace OMA.X_mo_38011

open Matrix InnerProductSpace Module OMA.S_mo_38011

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev GLN (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

private theorem gs_diagonal {n : ℕ} (f : Basis (Fin n) ℂ (E n))
    (h : Module.finrank ℂ (E n) = Fintype.card (Fin n)) (i : Fin n) :
    ∃ r : ℝ, 0 < r ∧ (gramSchmidtOrthonormalBasis h f).toBasis.toMatrix f i i = (r : ℂ) := by
  let w := gramSchmidt ℂ f i
  have wn : w ≠ 0 := gramSchmidt_ne_zero i f.linearIndependent
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr wn
  have nonzero : gramSchmidtNormed ℂ f i ≠ 0 := by
    intro hz
    have hw := gramSchmidtNormed_unit_length i f.linearIndependent
    rw [hz, norm_zero] at hw
    exact zero_ne_one hw
  have inner_eq : inner ℂ w (f i) = inner ℂ w w := by
    conv_lhs => rw [gramSchmidt_def'' ℂ f i]
    rw [inner_add_right, inner_sum]
    change inner ℂ w w + _ = inner ℂ w w
    conv_rhs => rw [← add_zero (inner ℂ w w)]
    apply congrArg (inner ℂ w w + ·)
    apply Finset.sum_eq_zero
    intro k hk
    rw [inner_smul_right, show inner ℂ w (gramSchmidt ℂ f k) = 0 from
      gramSchmidt_orthogonal ℂ f (Finset.mem_Iio.mp hk).ne', mul_zero]
  refine ⟨‖w‖, hp, ?_⟩
  rw [Basis.toMatrix_apply]
  change (gramSchmidtOrthonormalBasis h f).repr (f i) i = _
  rw [OrthonormalBasis.repr_apply_apply, gramSchmidtOrthonormalBasis_apply h nonzero]
  change inner ℂ ((‖w‖ : ℂ)⁻¹ • w) (f i) = _
  rw [inner_smul_left, inner_eq, inner_self_eq_norm_sq_to_K]
  simp only [map_inv₀, Complex.conj_ofReal]
  have hnorm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  change (‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 = (‖w‖ : ℂ)
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]

private theorem qr_exists {n : ℕ} (g : GLN n) :
    ∃ U R : Mat n, U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsUpperPosReal n R ∧ g.val = U * R := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let T := Matrix.toLinAlgEquiv b.toBasis
  let f := b.toBasis.map (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map T.toMonoidHom g))
  have h : Module.finrank ℂ (E n) = Fintype.card (Fin n) := by simp [E]
  let q := gramSchmidtOrthonormalBasis h f
  have hg : b.toBasis.toMatrix f = g.val := by
    rw [← LinearMap.toMatrixAlgEquiv_toLinAlgEquiv b.toBasis g.val]
    ext i j
    rw [Basis.toMatrix_apply]
    change b.toBasis.repr (T g.val (b.toBasis j)) i = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
  refine ⟨b.toBasis.toMatrix q, q.toBasis.toMatrix f,
    b.toMatrix_orthonormalBasis_mem_unitary q, ⟨?_, gs_diagonal f h⟩, ?_⟩
  · exact gramSchmidtOrthonormalBasis_inv_isUpperTriangular h f
  · exact hg.symm.trans (b.toBasis.toMatrix_mul_toMatrix q.toBasis f).symm

private theorem upper_mul_diag {n : ℕ} {A B : Mat n}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl | hl
    · rw [hA (i := i) (j := k) hl, zero_mul]
    · rw [hB (i := k) (j := i) hl, mul_zero]
  · simp

private theorem upper_mul {n : ℕ} {A B : Mat n}
    (hA : IsUpperPosReal n A) (hB : IsUpperPosReal n B) :
    IsUpperPosReal n (A * B) := by
  refine ⟨Matrix.BlockTriangular.mul hA.1 hB.1, ?_⟩
  intro i
  obtain ⟨r, hr, hri⟩ := hA.2 i
  obtain ⟨s, hs, hsi⟩ := hB.2 i
  exact ⟨r * s, mul_pos hr hs, by rw [upper_mul_diag hA.1 hB.1, hri, hsi, Complex.ofReal_mul]⟩

private theorem upper_isUnit {n : ℕ} {A : Mat n} (h : IsUpperPosReal n A) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular h.1, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  obtain ⟨r, hr, hri⟩ := h.2 i
  exact hri ▸ Complex.ofReal_ne_zero.mpr hr.ne'

private theorem upper_inv {n : ℕ} (g : GLN n) (h : IsUpperPosReal n g.val) :
    IsUpperPosReal n g.inv := by
  let := Matrix.invertibleOfIsUnitDet g.val ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  have h' : g.inv.IsUpperTriangular := by
    change (↑g⁻¹ : Mat n).IsUpperTriangular
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) h.1
  refine ⟨h', ?_⟩
  intro i
  obtain ⟨r, hr, hri⟩ := h.2 i
  have hd := congrArg (fun A : Mat n => A i i) g.val_inv
  change (g.val * g.inv) i i = (1 : Mat n) i i at hd
  rw [upper_mul_diag h.1 h', Matrix.one_apply_eq, hri] at hd
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right hd

private def unitaryUnit {n : ℕ} (A : Mat n)
    (h : A ∈ Matrix.unitaryGroup (Fin n) ℂ) : GLN n :=
  ⟨A, star A, Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩

private theorem unitary_inv_eq {n : ℕ} (g : GLN n)
    (h : g.val ∈ Matrix.unitaryGroup (Fin n) ℂ) : g.inv = star g.val := by
  have eq : g = unitaryUnit g.val h := Units.ext rfl
  exact congrArg Units.inv eq

private theorem unitary_inv {n : ℕ} (g : GLN n)
    (h : g.val ∈ Matrix.unitaryGroup (Fin n) ℂ) : g.inv ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [unitary_inv_eq g h, Matrix.mem_unitaryGroup_iff, star_star]
  exact Matrix.mem_unitaryGroup_iff'.mp h

private theorem upper_unitary_eq_one {n : ℕ} (g : GLN n)
    (hu : g.val ∈ Matrix.unitaryGroup (Fin n) ℂ) (hr : IsUpperPosReal n g.val) :
    g = 1 := by
  have hinv := upper_inv g hr
  have hs : star g.val = g.inv := (unitary_inv_eq g hu).symm
  apply Units.ext
  ext i j
  change g.val i j = (1 : Mat n) i j
  rcases lt_trichotomy j i with hij | rfl | hij
  · rw [hr.1 i j hij, Matrix.one_apply_ne hij.ne']
  · obtain ⟨r, hrp, hri⟩ := hr.2 j
    have hrii : g.inv j j = (r : ℂ) := by
      rw [← hs, star_eq_conjTranspose, conjTranspose_apply, hri, Complex.star_def,
        Complex.conj_ofReal]
    have hd := congrArg (fun A : Mat n => A j j) g.val_inv
    change (g.val * g.inv) j j = (1 : Mat n) j j at hd
    rw [upper_mul_diag hr.1 hinv.1, hri, hrii, Matrix.one_apply_eq] at hd
    have hrr : r * r = 1 := by exact_mod_cast hd
    have hr1 : r = 1 := by nlinarith
    simp [hri, hr1]
  · have hz : (star g.val) j i = 0 := by rw [hs, hinv.1 j i hij]
    rw [star_eq_conjTranspose, conjTranspose_apply, star_eq_zero] at hz
    rw [hz, Matrix.one_apply_ne hij.ne]

private theorem qr_unique {n : ℕ} {U R V S : Mat n}
    (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hr : IsUpperPosReal n R)
    (hv : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : IsUpperPosReal n S)
    (h : U * R = V * S) : U = V ∧ R = S := by
  let u := unitaryUnit U hu
  let v := unitaryUnit V hv
  let r : GLN n := (upper_isUnit hr).unit
  let s : GLN n := (upper_isUnit hs).unit
  have rr : r.val = R := (upper_isUnit hr).unit_spec
  have ss : s.val = S := (upper_isUnit hs).unit_spec
  have he : u * r = v * s := Units.ext (by
    change U * r.val = V * s.val
    rwa [rr, ss])
  have hd : u⁻¹ * v = r * s⁻¹ := calc
    _ = u⁻¹ * (v * s) * s⁻¹ := by group
    _ = u⁻¹ * (u * r) * s⁻¹ := by rw [he]
    _ = _ := by group
  have hq : u⁻¹ * v = 1 := upper_unitary_eq_one _
    ((Matrix.unitaryGroup (Fin n) ℂ).mul_mem (unitary_inv u hu) hv) (by
      rw [hd]
      exact upper_mul (rr.symm ▸ hr) (upper_inv s (ss.symm ▸ hs)))
  have uv : u = v := inv_mul_eq_one.mp hq
  have rs : r = s := by rw [uv] at he; exact mul_left_cancel he
  exact ⟨congrArg Units.val uv, rr.symm.trans ((congrArg Units.val rs).trans ss)⟩

private abbrev J (n : ℕ) : Mat n := Fin.revPerm.permMatrix ℂ

private theorem rev_inv (n : ℕ) : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := rfl

private theorem J_sq (n : ℕ) : J n * J n = 1 := by
  rw [← Matrix.permMatrix_mul]
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    exact Equiv.ext Fin.rev_rev
  rw [h, Matrix.permMatrix_one]

private theorem J_transpose (n : ℕ) : (J n).transpose = J n := by
  rw [Matrix.transpose_permMatrix, rev_inv]

private theorem J_star (n : ℕ) : star (J n) = J n := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, rev_inv]

private def jUnit (n : ℕ) : GLN n := ⟨J n, J n, J_sq n, J_sq n⟩

private theorem jUnit_inv (n : ℕ) : (jUnit n)⁻¹ = jUnit n := Units.ext rfl

private theorem jUnit_mem (n : ℕ) : (jUnit n).val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  change J n ∈ _
  rw [Matrix.mem_unitaryGroup_iff, J_star, J_sq]

private theorem J_mul_apply {n : ℕ} (A : Mat n) (i k : Fin n) :
    (J n * A) i k = A i.rev k := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

private theorem mul_J_apply {n : ℕ} (A : Mat n) (i k : Fin n) :
    (A * J n) i k = A i k.rev := by
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

private def transUnit {n : ℕ} (g : GLN n) : GLN n :=
  ⟨g.val.transpose, g.inv.transpose,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩

private theorem transUnit_one (n : ℕ) : transUnit (1 : GLN n) = 1 :=
  Units.ext Matrix.transpose_one

private theorem transUnit_inv {n : ℕ} (g : GLN n) : transUnit g⁻¹ = (transUnit g)⁻¹ :=
  Units.ext rfl

private theorem transUnit_mul {n : ℕ} (g h : GLN n) :
    transUnit (g * h) = transUnit h * transUnit g :=
  Units.ext (Matrix.transpose_mul _ _)

private def theta (n : ℕ) : GLN n →* GLN n :=
  (MulAut.conj (jUnit n)).toMonoidHom.comp
    { toFun := fun g => (transUnit g)⁻¹
      map_one' := by rw [transUnit_one, inv_one]
      map_mul' := by intro g h; rw [transUnit_mul, _root_.mul_inv_rev] }

private theorem theta_apply {n : ℕ} (g : GLN n) :
    theta n g = jUnit n * (transUnit g)⁻¹ * jUnit n := by
  change jUnit n * (transUnit g)⁻¹ * (jUnit n)⁻¹ = _
  rw [jUnit_inv]

private theorem theta_fixed {n : ℕ} (g : GLN n) :
    theta n g = g ↔ transUnit g * jUnit n * g = jUnit n := by
  let j := jUnit n
  change j * (transUnit g)⁻¹ * j⁻¹ = g ↔ transUnit g * j * g = j
  have hj : j⁻¹ = j := jUnit_inv n
  have hfix : (transUnit g * j * g = j) ↔
      (transUnit g * j⁻¹ * g = j⁻¹) := by rw [hj]
  rw [hfix]
  constructor
  · intro h
    calc
      transUnit g * j⁻¹ * g =
          transUnit g * j⁻¹ * (j * (transUnit g)⁻¹ * j⁻¹) :=
        congrArg (fun z => transUnit g * j⁻¹ * z) h.symm
      _ = j⁻¹ := by group
  · intro h
    calc
      j * (transUnit g)⁻¹ * j⁻¹ =
          j * (transUnit g)⁻¹ * (transUnit g * j⁻¹ * g) := by rw [h]
      _ = g := by group

private theorem theta_unitary {n : ℕ} (g : GLN n)
    (h : g.val ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (theta n g).val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [theta_apply]
  exact (Matrix.unitaryGroup (Fin n) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin n) ℂ).mul_mem (jUnit_mem n)
      (Matrix.transpose_mem_unitaryGroup_iff.mpr (unitary_inv g h))) (jUnit_mem n)

private theorem theta_entries {n : ℕ} (g : GLN n) (i k : Fin n) :
    (theta n g).val i k = g.inv k.rev i.rev := by
  rw [theta_apply]
  change (J n * g.inv.transpose * J n) i k = _
  rw [mul_J_apply, J_mul_apply, Matrix.transpose_apply]

private theorem theta_upper {n : ℕ} (g : GLN n) (h : IsUpperPosReal n g.val) :
    IsUpperPosReal n (theta n g).val := by
  have hg := upper_inv g h
  constructor
  · intro i k hk
    rw [theta_entries, hg.1 k.rev i.rev (Fin.rev_lt_rev.mpr hk)]
  · intro i
    rw [theta_entries]
    exact hg.2 i.rev

private noncomputable def a : ℂ := (1 + Complex.I) / 2
private noncomputable def b : ℂ := (1 - Complex.I) / 2

private noncomputable def P (n : ℕ) : Mat n := a • (1 : Mat n) + b • J n

private theorem P_sq (n : ℕ) : P n * P n = J n := by
  have h₀ : a * a + b * b = 0 := by
    unfold a b
    linear_combination Complex.I_sq / 2
  have h₁ : a * b + b * a = 1 := by
    unfold a b
    linear_combination -Complex.I_sq / 2
  unfold P
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, J_sq,
    smul_add, smul_smul]
  calc
    (a * a) • (1 : Mat n) + (a * b) • J n + ((b * a) • J n + (b * b) • (1 : Mat n)) =
        (a * a + b * b) • (1 : Mat n) + (a * b + b * a) • J n := by
          simp only [add_smul]
          abel
    _ = _ := by simp [h₀, h₁]

private theorem P_transpose (n : ℕ) : (P n).transpose = P n := by
  simp only [P, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, J_transpose]

private noncomputable def pUnit (n : ℕ) : GLN n :=
  ⟨P n, P n * J n,
    by rw [← Matrix.mul_assoc, P_sq, J_sq],
    by
      calc
        P n * J n * P n = (P n * P n) * (P n * P n) := by
          conv_lhs => rw [← P_sq n]
          noncomm_ring
        _ = 1 := by rw [P_sq, J_sq]⟩

private theorem transUnit_p (n : ℕ) : transUnit (pUnit n) = pUnit n :=
  Units.ext (P_transpose n)

private theorem p_mul_j_mul_p (n : ℕ) : pUnit n * jUnit n * pUnit n = 1 := by
  exact Units.ext (pUnit n).inv_val

private theorem j_eq_pinv_mul_pinv (n : ℕ) :
    jUnit n = (pUnit n)⁻¹ * (pUnit n)⁻¹ := by
  calc
    _ = (pUnit n)⁻¹ * (pUnit n * jUnit n * pUnit n) * (pUnit n)⁻¹ := by group
    _ = _ := by rw [p_mul_j_mul_p, mul_one]

private theorem conj_fixed {n : ℕ} (g : GLN n) :
    theta n (MulAut.conj (pUnit n) g) = MulAut.conj (pUnit n) g ↔
      transUnit g * g = 1 := by
  let p := pUnit n
  have hp : transUnit p = p := transUnit_p n
  have h₁ : p * jUnit n * p = 1 := p_mul_j_mul_p n
  have h₂ : jUnit n = p⁻¹ * p⁻¹ := j_eq_pinv_mul_pinv n
  rw [theta_fixed]
  change transUnit (p * g * p⁻¹) * jUnit n * (p * g * p⁻¹) = jUnit n ↔ _
  rw [transUnit_mul, transUnit_mul, transUnit_inv, hp]
  have he : p⁻¹ * (transUnit g * p) * jUnit n * (p * g * p⁻¹) =
      p⁻¹ * transUnit g * (p * jUnit n * p) * g * p⁻¹ := by group
  rw [he, h₁, mul_one, h₂, mul_assoc p⁻¹ (transUnit g) g, mul_right_cancel_iff]
  exact ⟨fun h => mul_left_cancel (h.trans (mul_one _).symm), fun h => by rw [h, mul_one]⟩

private noncomputable def embed (n : ℕ) : ComplexOrthogonalGroup n →* GLN n :=
  (MulAut.conj (pUnit n)).toMonoidHom.comp (ComplexOrthogonalGroup n).subtype

private theorem embed_fixed {n : ℕ} (g : ComplexOrthogonalGroup n) :
    theta n (embed n g) = embed n g := by
  change theta n (MulAut.conj (pUnit n) g.val) = MulAut.conj (pUnit n) g.val
  apply (conj_fixed g.val).mpr
  exact Units.ext g.property

private theorem fixed_lift {n : ℕ} (g : GLN n) (h : theta n g = g) :
    ∃ x : ComplexOrthogonalGroup n, embed n x = g := by
  let f := MulAut.conj (pUnit n)
  let x := f.symm g
  have hx : f x = g := f.apply_symm_apply g
  have ho : transUnit x * x = 1 := (conj_fixed x).mp (by change theta n (f x) = f x; rwa [hx])
  have hm : x ∈ ComplexOrthogonalGroup n := congrArg Units.val ho
  exact ⟨⟨x, hm⟩, hx⟩

private theorem factors_fixed {n : ℕ} (x u r : GLN n) (hx : theta n x = x)
    (hu : u.val ∈ Matrix.unitaryGroup (Fin n) ℂ) (hr : IsUpperPosReal n r.val)
    (h : x = u * r) : theta n u = u ∧ theta n r = r := by
  have he : (theta n u).val * (theta n r).val = u.val * r.val := by
    change ((theta n u) * (theta n r)).val = (u * r).val
    rw [← map_mul, ← h, hx]
  obtain ⟨hU, hR⟩ := qr_unique (theta_unitary u hu) (theta_upper r hr) hu hr he
  exact ⟨Units.ext hU, Units.ext hR⟩

private theorem existence_proof (n : ℕ) :
    ∃ (m : ℕ) (φ : ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin m) ℂ),
      Function.Injective φ ∧
      Continuous (fun g : ComplexOrthogonalGroup n => (φ g : Matrix (Fin m) (Fin m) ℂ)) ∧
      (∀ g : ComplexOrthogonalGroup n,
        ∃! ur : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ,
          ur.1 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
          IsUpperPosReal m ur.2 ∧
          (φ g : Matrix (Fin m) (Fin m) ℂ) = ur.1 * ur.2) ∧
      (∀ (g : ComplexOrthogonalGroup n) (U R : Matrix (Fin m) (Fin m) ℂ),
        U ∈ Matrix.unitaryGroup (Fin m) ℂ →
        IsUpperPosReal m R →
        (φ g : Matrix (Fin m) (Fin m) ℂ) = U * R →
        (∃ u : ComplexOrthogonalGroup n, (φ u : Matrix (Fin m) (Fin m) ℂ) = U) ∧
        (∃ r : ComplexOrthogonalGroup n, (φ r : Matrix (Fin m) (Fin m) ℂ) = R)) := by
  refine ⟨n, embed n, ?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    exact (MulAut.conj (pUnit n)).injective h
  · change Continuous (fun g : ComplexOrthogonalGroup n => P n * g.val.val * (pUnit n).inv)
    fun_prop
  · intro g
    obtain ⟨U, R, hu, hr, h⟩ := qr_exists (embed n g)
    refine ⟨(U, R), ⟨hu, hr, h⟩, ?_⟩
    rintro ⟨V, S⟩ ⟨hv, hs, hv_eq⟩
    obtain ⟨heU, heR⟩ := qr_unique hv hs hu hr (hv_eq.symm.trans h)
    exact Prod.ext heU heR
  · intro g U R hu hr h
    let u := unitaryUnit U hu
    let r : GLN n := (upper_isUnit hr).unit
    have hrval : r.val = R := (upper_isUnit hr).unit_spec
    have hg : embed n g = u * r := Units.ext (by change (embed n g).val = U * r.val; rwa [hrval])
    obtain ⟨hU, hR⟩ := factors_fixed (embed n g) u r (embed_fixed g) hu (hrval.symm ▸ hr) hg
    obtain ⟨y, hy⟩ := fixed_lift u hU
    obtain ⟨z, hz⟩ := fixed_lift r hR
    exact ⟨⟨y, congrArg Units.val hy⟩, ⟨z, (congrArg Units.val hz).trans hrval⟩⟩

end OMA.X_mo_38011

open OMA.X_mo_38011 in
theorem OMA.solution : type_of% @OMA.S_mo_38011.main := by
  exact existence_proof
