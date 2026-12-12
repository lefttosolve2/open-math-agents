import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1

-- Credit: @billylubanski
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Pure arithmetic input. Seek many simultaneous rational solutions on
one cubic, distinguished by the valuation parities of their x coordinates
at selected primes dividing B. No group laws or ranks occur here.
Restricting to curves with a rational point of order two is a sufficient
approach to the unrestricted question. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ A B : ℤ, B ≠ 0 ∧ A^2 - 4*B ≠ 0 ∧
    ∃ (p : Fin m → B.natAbs.primeFactors) (x y : Fin m → ℚ),
      (∀ i, x i ≠ 0 ∧ y i ^ 2 = x i ^ 3 + (A : ℚ) * x i ^ 2 + (B : ℚ) * x i) ∧
      ∀ i j, ((padicValRat (p j).val (x i) : ℤ) : ZMod 2) = if i = j then 1 else 0

/-- The descent characters for this two-torsion model, and finite generation. -/
def H2 : Prop :=
  ∀ A B : ℤ, B ≠ 0 → A^2 - 4*B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, (A : ℚ), 0, (B : ℚ), 0⟩
    E.IsElliptic ∧ Module.Finite ℤ E.Point ∧
    ∀ (m : ℕ) (p : Fin m → B.natAbs.primeFactors),
      ∃ χ : E.Point →+ (Fin m → ZMod 2),
        ∀ x y : ℚ, x ≠ 0 → y^2 = x^3 + (A : ℚ)*x^2 + (B : ℚ)*x →
        ∃ P : E.Point, ∀ j, χ P j = ((padicValRat (p j).val x : ℤ) : ZMod 2)

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R2.lean#L524-L596 (via LTS Wiki)
/-- `[A : m A] = [A_tors : m A ∩ A_tors] * m ^ rank A` for a finitely generated abelian group. -/
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

/-- The rational two-torsion is exactly the torsion correction to the first descent. -/
theorem rational_two_index (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) =
      2 ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := by
  let T := (Submodule.torsion ℤ A).toAddSubgroup
  let f := nsmulAddMonoidHom (α := A) 2
  let g := nsmulAddMonoidHom (α := T) 2
  have isT (x : A) : x ∈ T ↔ IsOfFinAddOrder x := by
    change x ∈ (Submodule.torsion ℤ A).toAddSubgroup ↔ _
    rw [Submodule.torsion_int]; rfl
  have liftT (x : A) (hx : (2 : ℕ) • x ∈ T) : x ∈ T := by
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((isT _).mp hx)
    exact (isT _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n * 2, by positivity, by rw [mul_smul, he]⟩)
  have sub : f.range.addSubgroupOf T = g.range := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      have hy' : (2 : ℕ) • y = x.val := hy
      exact ⟨⟨y,liftT y (hy' ▸ x.property)⟩, Subtype.ext hy'⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
  have hfin : Finite (Submodule.torsion ℤ A) := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have : Finite T := hfin
  have h1 := g.ker.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have h2 := g.range.card_mul_index
  have index_eq : g.range.index = Nat.card g.ker := by
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos ((h2.trans h1.symm).trans (Nat.mul_comm ..))
  let e : g.ker ≃ f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val, liftT x.val (show (2 : ℕ) • x.val ∈ T from
        (show (2 : ℕ) • x.val = 0 from x.property) ▸ T.zero_mem)⟩, Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change f.range.index = _
  rw [index_range_nsmul_eq]
  change (f.range.addSubgroupOf T).index * _ = _
  rw [sub,index_eq,Nat.card_congr e,Nat.mul_comm]
/-- Inject the two-torsion into four tags. Besides infinity and (0,0),
the two remaining possibilities are the roots of x²+Ax+B, distinguished
by the sign of 2x+A. This avoids a separability assumption in this bound. -/
theorem kernel_bound (A B : ℤ) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0, (A : ℚ), 0, (B : ℚ), 0⟩
    let K := (nsmulAddMonoidHom (α := E.Point) 2).ker
    0 < Nat.card K ∧ Nat.card K ≤ 4 := by
  intro E K
  let tag : E.Point → Fin 4
    | 0 => 0
    | Point.some x _ _ => if x = 0 then 1 else if 2*x + A < 0 then 2 else 3
  have root {x y : ℚ} (h : E.Nonsingular x y) (hk : Point.some x y h ∈ K) :
      y = 0 ∧ (x = 0 ∨ x^2 + (A : ℚ)*x + B = 0) := by
    change (2 : ℕ) • Point.some x y h = 0 at hk
    rw [two_nsmul] at hk
    have he := eq_neg_of_add_eq_zero_left hk
    rw [Point.neg_some] at he
    have hy := (Point.some.inj he).2
    simp [E, negY] at hy
    have hy0 : y = 0 := by linarith
    have hc := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
    simp [E, hy0] at hc
    exact ⟨hy0, mul_eq_zero.mp (show x * (x^2 + (A : ℚ)*x + B) = 0 by linarith)⟩
  have inj : Function.Injective (fun P : K => tag P.val) := by
    rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
    change tag P = tag Q at he
    apply Subtype.ext
    change P = Q
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some x y h => simp only [tag] at he; split_ifs at he <;> contradiction
    | some x y h =>
      cases Q with
      | zero => simp only [tag] at he; split_ifs at he <;> contradiction
      | some u v l =>
        obtain ⟨hy, hx⟩ := root h hP
        obtain ⟨hv, hu⟩ := root l hQ
        have hxu : x = u := by
          simp only [tag] at he
          by_cases h0 : x = 0
          · subst x; split_ifs at he <;> first | contradiction | assumption | simp_all
          by_cases hu0 : u = 0
          · simp only [if_neg h0, if_pos hu0] at he; split at he <;> contradiction
          have hxx := hx.resolve_left h0
          have huu := hu.resolve_left hu0
          have hm : (x-u)*(x+u+A) = 0 := by linarith
          rcases mul_eq_zero.mp hm with heq|heq
          · exact sub_eq_zero.mp heq
          simp only [if_neg h0, if_neg hu0] at he
          split_ifs at he <;> first | contradiction | linarith
        exact Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨hxu, hy.trans hv.symm⟩
  have : Finite K := Finite.of_injective _ inj
  exact ⟨Nat.card_pos, by simpa using Nat.card_le_card_of_injective _ inj⟩

/-- Independent parity characters cost at most two ranks of torsion. -/
theorem rank_certificate {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (ht : let K := (nsmulAddMonoidHom (α := G) 2).ker
          0 < Nat.card K ∧ Nat.card K ≤ 4)
    {m : ℕ} (χ : G →+ (Fin m → ZMod 2)) (P : Fin m → G)
    (h : ∀ i j, χ (P i) j = if i = j then 1 else 0) :
    m ≤ Module.finrank ℤ G + 2 := by
  have surj : Function.Surjective χ := by
    intro v
    refine ⟨∑ i, if v i = 0 then 0 else P i, ?_⟩
    ext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · split
      · rename_i h0; simp [h0]
      · rename_i h0
        have hj : v j = 1 := by
          have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact h01 _ h0
        simp [h, hj]
    · intro i _ hij
      split <;> simp [h, hij]
    · simp
  let D := (nsmulAddMonoidHom (α := G) 2).range
  have hD : D ≤ χ.ker := by
    rintro _ ⟨x,rfl⟩
    rw [AddMonoidHom.mem_ker]
    change χ ((2 : ℕ) • x) = 0
    rw [map_nsmul, two_nsmul]
    ext j
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
  have he : D.index = 2 ^ Module.finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) 2).ker :=
    rational_two_index G
  have hp : 0 < D.index := he.symm ▸ Nat.mul_pos (by positivity) ht.1
  have hle := Nat.le_of_dvd hp (AddSubgroup.index_dvd_of_le hD)
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj,
    AddSubgroup.card_top, Nat.card_fun, Nat.card_fin,
    Nat.card_zmod, he] at hle
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact hle.trans (Nat.mul_le_mul_left _ ht.2)

end

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1.H1 := by
  intro arith descent n
  obtain ⟨A, B, hB, hD, p, x, y, hxy, hpar⟩ := arith (n+2)
  let E : WeierstrassCurve.Affine ℚ := ⟨0, (A : ℚ), 0, (B : ℚ), 0⟩
  obtain ⟨hell, hfin, hm⟩ := descent A B hB hD
  obtain ⟨χ, hχ⟩ := hm (n+2) p
  choose P hP using fun i => hχ (x i) (y i) (hxy i).1 (hxy i).2
  have : Module.Finite ℤ E.Point := hfin
  have hr := rank_certificate (G := E.Point) (kernel_bound A B) χ P
    (fun i j => (hP i j).trans (hpar i j))
  exact ⟨E, hell, by omega⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1
