import OMAStatements.S_mo_507986

/-!
# Proof of Covariant vs. Contravariant Dieudonné Modules (MO 507986)

Purely constructive proof (zero `Classical.choice`) of `OMA.S_mo_507986.main`:
- Explicit construction of `dualMod W M` on `WLinForm W M` with
  `(F^∨ φ)(x) = σ(φ(V x))` and `(V^∨ φ)(x) = σ⁻¹(φ(F x))`
- Contravariant functoriality `dualHom`
- Direct-sum duality isomorphism `(M₁ ⊕ M₂)^∨ ≅ M₁^∨ ⊕ M₂^∨`
- Double-duality reflexivity isomorphism `M ≅ (M^∨)^∨` for finite free modules
- Slope / Newton-polygon duality law for `p`-torsion-free `F`-isoclinic modules
-/

namespace OMA.S_mo_507986

section WittLemmas

variable (W : WittRing)

private theorem w_add_zero (a : W.El) : W.add a W.zero = a := by
  rw [W.add_comm, W.zero_add]

private theorem w_add_cancel_left {a b c : W.El} (h : W.add a b = W.add a c) : b = c := by
  have h1 := congrArg (W.add (W.neg a)) h
  rw [← W.add_assoc, ← W.add_assoc, W.add_left_neg, W.zero_add, W.zero_add] at h1
  exact h1

private theorem w_right_distrib (a b c : W.El) :
    W.mul (W.add a b) c = W.add (W.mul a c) (W.mul b c) := by
  rw [W.mul_comm, W.left_distrib, W.mul_comm c a, W.mul_comm c b]

private theorem w_mul_zero (a : W.El) : W.mul a W.zero = W.zero := by
  have h : W.add (W.mul a W.zero) (W.mul a W.zero) = W.add (W.mul a W.zero) W.zero := by
    rw [← W.left_distrib, W.zero_add, w_add_zero]
  exact w_add_cancel_left W h

private theorem w_neg_eq_of_add_eq_zero {a b : W.El} (h : W.add a b = W.zero) : a = W.neg b := by
  have h1 : W.add b a = W.add b (W.neg b) := by
    rw [W.add_comm b a, h, W.add_comm b (W.neg b), W.add_left_neg]
  exact w_add_cancel_left W h1

private theorem w_neg_add (a b : W.El) : W.neg (W.add a b) = W.add (W.neg a) (W.neg b) := by
  symm
  apply w_neg_eq_of_add_eq_zero W
  calc W.add (W.add (W.neg a) (W.neg b)) (W.add a b)
      = W.add (W.neg a) (W.add (W.neg b) (W.add b a)) := by
        rw [W.add_assoc, W.add_comm a b]
    _ = W.add (W.neg a) (W.add (W.add (W.neg b) b) a) := by
        rw [← W.add_assoc (W.neg b)]
    _ = W.zero := by
        rw [W.add_left_neg, W.zero_add, W.add_left_neg]

private theorem w_mul_neg_right (a b : W.El) : W.mul a (W.neg b) = W.neg (W.mul a b) := by
  apply w_neg_eq_of_add_eq_zero W
  rw [← W.left_distrib, W.add_left_neg, w_mul_zero]

private theorem frobInv_p : W.frobInv W.p = W.p := by
  have h := congrArg W.frobInv W.frob_p
  rw [W.frobInv_frob] at h
  exact h.symm

private theorem frobInv_add (a b : W.El) :
    W.frobInv (W.add a b) = W.add (W.frobInv a) (W.frobInv b) := by
  have h : W.frob (W.add (W.frobInv a) (W.frobInv b)) = W.add a b := by
    rw [W.frob_add, W.frob_frobInv, W.frob_frobInv]
  have h2 := congrArg W.frobInv h
  rw [W.frobInv_frob] at h2
  exact h2.symm

private theorem frobInv_mul (a b : W.El) :
    W.frobInv (W.mul a b) = W.mul (W.frobInv a) (W.frobInv b) := by
  have h : W.frob (W.mul (W.frobInv a) (W.frobInv b)) = W.mul a b := by
    rw [W.frob_mul, W.frob_frobInv, W.frob_frobInv]
  have h2 := congrArg W.frobInv h
  rw [W.frobInv_frob] at h2
  exact h2.symm

private theorem iter_frob_frobInv :
    ∀ (k : Nat) (a : W.El), iter W.frob k (iter W.frobInv k a) = a
  | 0, _ => rfl
  | k + 1, a => by
    show W.frob (iter W.frob k (W.frobInv (iter W.frobInv k a))) = a
    have hcomm : ∀ n x, iter W.frob n (W.frobInv x) = W.frobInv (iter W.frob n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro x
        show W.frob (iter W.frob n (W.frobInv x)) = W.frobInv (W.frob (iter W.frob n x))
        rw [ih x, W.frob_frobInv, W.frobInv_frob]
    rw [hcomm k, iter_frob_frobInv k, W.frob_frobInv]

private theorem iter_frobInv_frob :
    ∀ (k : Nat) (a : W.El), iter W.frobInv k (iter W.frob k a) = a
  | 0, _ => rfl
  | k + 1, a => by
    show W.frobInv (iter W.frobInv k (W.frob (iter W.frob k a))) = a
    have hcomm : ∀ n x, iter W.frobInv n (W.frob x) = W.frob (iter W.frobInv n x) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro x
        show W.frobInv (iter W.frobInv n (W.frob x)) = W.frob (W.frobInv (iter W.frobInv n x))
        rw [ih x, W.frobInv_frob, W.frob_frobInv]
    rw [hcomm k, iter_frobInv_frob k, W.frobInv_frob]

private theorem iter_frob_add :
    ∀ (k : Nat) (a b : W.El), iter W.frob k (W.add a b) = W.add (iter W.frob k a) (iter W.frob k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show W.frob (iter W.frob k (W.add a b)) = W.add (W.frob (iter W.frob k a)) (W.frob (iter W.frob k b))
    rw [iter_frob_add k a b, W.frob_add]

private theorem iter_frob_mul :
    ∀ (k : Nat) (a b : W.El), iter W.frob k (W.mul a b) = W.mul (iter W.frob k a) (iter W.frob k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show W.frob (iter W.frob k (W.mul a b)) = W.mul (W.frob (iter W.frob k a)) (W.frob (iter W.frob k b))
    rw [iter_frob_mul k a b, W.frob_mul]

private theorem iter_frobInv_add :
    ∀ (k : Nat) (a b : W.El),
      iter W.frobInv k (W.add a b) = W.add (iter W.frobInv k a) (iter W.frobInv k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show W.frobInv (iter W.frobInv k (W.add a b)) =
      W.add (W.frobInv (iter W.frobInv k a)) (W.frobInv (iter W.frobInv k b))
    rw [iter_frobInv_add k a b, frobInv_add]

private theorem iter_frobInv_mul :
    ∀ (k : Nat) (a b : W.El),
      iter W.frobInv k (W.mul a b) = W.mul (iter W.frobInv k a) (iter W.frobInv k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show W.frobInv (iter W.frobInv k (W.mul a b)) =
      W.mul (W.frobInv (iter W.frobInv k a)) (W.frobInv (iter W.frobInv k b))
    rw [iter_frobInv_mul k a b, frobInv_mul]

private theorem iter_frob_one : ∀ (k : Nat), iter W.frob k W.one = W.one
  | 0 => rfl
  | k + 1 => by
    show W.frob (iter W.frob k W.one) = W.one
    rw [iter_frob_one k, W.frob_one]

private theorem iter_frobInv_one : ∀ (k : Nat), iter W.frobInv k W.one = W.one
  | 0 => rfl
  | k + 1 => by
    show W.frobInv (iter W.frobInv k W.one) = W.one
    rw [iter_frobInv_one k]
    have h := congrArg W.frobInv W.frob_one
    rw [W.frobInv_frob] at h
    exact h.symm

private theorem iter_frob_p : ∀ (k : Nat), iter W.frob k W.p = W.p
  | 0 => rfl
  | k + 1 => by
    show W.frob (iter W.frob k W.p) = W.p
    rw [iter_frob_p k, W.frob_p]

private theorem iter_frobInv_p : ∀ (k : Nat), iter W.frobInv k W.p = W.p
  | 0 => rfl
  | k + 1 => by
    show W.frobInv (iter W.frobInv k W.p) = W.p
    rw [iter_frobInv_p k, frobInv_p]

private theorem iter_frob_wPow_p (k : Nat) :
    ∀ (r : Nat), iter W.frob k (wPow W W.p r) = wPow W W.p r
  | 0 => iter_frob_one W k
  | r + 1 => by
    show iter W.frob k (W.mul W.p (wPow W W.p r)) = W.mul W.p (wPow W W.p r)
    rw [iter_frob_mul W k, iter_frob_p W k, iter_frob_wPow_p k r]

private theorem iter_frobInv_wPow_p (k : Nat) :
    ∀ (r : Nat), iter W.frobInv k (wPow W W.p r) = wPow W W.p r
  | 0 => iter_frobInv_one W k
  | r + 1 => by
    show iter W.frobInv k (W.mul W.p (wPow W W.p r)) = W.mul W.p (wPow W W.p r)
    rw [iter_frobInv_mul W k, iter_frobInv_p W k, iter_frobInv_wPow_p k r]

private theorem wPow_add (a : W.El) :
    ∀ (r t : Nat), wPow W a (r + t) = W.mul (wPow W a r) (wPow W a t)
  | 0, t => by
    show wPow W a (0 + t) = W.mul W.one (wPow W a t)
    rw [Nat.zero_add, W.one_mul]
  | r + 1, t => by
    show wPow W a (r + 1 + t) = W.mul (W.mul a (wPow W a r)) (wPow W a t)
    rw [Nat.succ_add, wPow, wPow_add a r t, W.mul_assoc]

end WittLemmas

section ModLemmas

variable {W : WittRing}

private theorem m_add_zero (M : DieudonneMod W) (x : M.El) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem m_add_cancel_left (M : DieudonneMod W) {x y z : M.El}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem m_F_zero (M : DieudonneMod W) : M.F M.zero = M.zero := by
  have h : M.add (M.F M.zero) (M.F M.zero) = M.add (M.F M.zero) M.zero := by
    rw [← M.F_add, M.zero_add, m_add_zero]
  exact m_add_cancel_left M h

private theorem m_V_zero (M : DieudonneMod W) : M.V M.zero = M.zero := by
  have h : M.add (M.V M.zero) (M.V M.zero) = M.add (M.V M.zero) M.zero := by
    rw [← M.V_add, M.zero_add, m_add_zero]
  exact m_add_cancel_left M h

private theorem wLinForm_map_zero {M : DieudonneMod W} (φ : WLinForm W M) :
    φ.toFun M.zero = W.zero := by
  have h : W.add (φ.toFun M.zero) (φ.toFun M.zero) = W.add (φ.toFun M.zero) W.zero := by
    rw [← φ.map_add, M.zero_add, w_add_zero]
  exact w_add_cancel_left W h

private theorem wLinForm_ext {M : DieudonneMod W} {φ ψ : WLinForm W M}
    (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext x
  exact h x

end ModLemmas

section DualConstruction

variable (W : WittRing)

/-- The explicit Dieudonné dual `M^∨ = Hom_W(M, W)` with
`(F^∨ φ)(x) = σ(φ(V x))` and `(V^∨ φ)(x) = σ⁻¹(φ(F x))`. -/
private def dualMod (M : DieudonneMod W) : DieudonneMod W where
  El := WLinForm W M
  zero :=
    { toFun := fun _ => W.zero
      map_add := fun _ _ => (W.zero_add W.zero).symm
      map_smul := fun a _ => (w_mul_zero W a).symm }
  add := fun φ ψ =>
    { toFun := fun x => W.add (φ.toFun x) (ψ.toFun x)
      map_add := fun x y => by
        rw [φ.map_add, ψ.map_add, W.add_assoc, W.add_assoc]
        apply congrArg (W.add _)
        rw [← W.add_assoc (φ.toFun y), W.add_comm (φ.toFun y) (ψ.toFun x), W.add_assoc]
      map_smul := fun a x => by
        rw [φ.map_smul, ψ.map_smul, ← W.left_distrib] }
  neg := fun φ =>
    { toFun := fun x => W.neg (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, w_neg_add]
      map_smul := fun a x => by rw [φ.map_smul, ← w_mul_neg_right] }
  smul := fun a φ =>
    { toFun := fun x => W.mul a (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, W.left_distrib]
      map_smul := fun b x => by
        rw [φ.map_smul, ← W.mul_assoc, W.mul_comm a b, W.mul_assoc] }
  add_assoc := fun φ ψ χ => wLinForm_ext (fun x => W.add_assoc (φ.toFun x) (ψ.toFun x) (χ.toFun x))
  add_comm := fun φ ψ => wLinForm_ext (fun x => W.add_comm (φ.toFun x) (ψ.toFun x))
  zero_add := fun φ => wLinForm_ext (fun x => W.zero_add (φ.toFun x))
  add_left_neg := fun φ => wLinForm_ext (fun x => W.add_left_neg (φ.toFun x))
  smul_add := fun a φ ψ => wLinForm_ext (fun x => W.left_distrib a (φ.toFun x) (ψ.toFun x))
  add_smul := fun a b φ => wLinForm_ext (fun x => w_right_distrib W a b (φ.toFun x))
  mul_smul := fun a b φ => wLinForm_ext (fun x => W.mul_assoc a b (φ.toFun x))
  one_smul := fun φ => wLinForm_ext (fun x => W.one_mul (φ.toFun x))
  F := fun φ =>
    { toFun := fun x => W.frob (φ.toFun (M.V x))
      map_add := fun x y => by rw [M.V_add, φ.map_add, W.frob_add]
      map_smul := fun a x => by
        rw [M.V_smul, φ.map_smul, W.frob_mul, W.frob_frobInv] }
  V := fun φ =>
    { toFun := fun x => W.frobInv (φ.toFun (M.F x))
      map_add := fun x y => by rw [M.F_add, φ.map_add, frobInv_add]
      map_smul := fun a x => by
        rw [M.F_smul, φ.map_smul, frobInv_mul, W.frobInv_frob] }
  F_add := fun φ ψ => wLinForm_ext (fun x => W.frob_add (φ.toFun (M.V x)) (ψ.toFun (M.V x)))
  F_smul := fun a φ => wLinForm_ext (fun x => W.frob_mul a (φ.toFun (M.V x)))
  V_add := fun φ ψ => wLinForm_ext (fun x => frobInv_add W (φ.toFun (M.F x)) (ψ.toFun (M.F x)))
  V_smul := fun a φ => wLinForm_ext (fun x => frobInv_mul W a (φ.toFun (M.F x)))
  FV_eq := fun φ => wLinForm_ext (fun x => by
    show W.frob (W.frobInv (φ.toFun (M.F (M.V x)))) = W.mul W.p (φ.toFun x)
    rw [W.frob_frobInv, M.FV_eq, φ.map_smul])
  VF_eq := fun φ => wLinForm_ext (fun x => by
    show W.frobInv (W.frob (φ.toFun (M.V (M.F x)))) = W.mul W.p (φ.toFun x)
    rw [W.frobInv_frob, M.VF_eq, φ.map_smul])

/-- Contravariant functorial action on morphisms: `f^∨(φ) = φ ∘ f`. -/
private def dualHom {M N : DieudonneMod W} (f : DieudonneHom W M N) :
    DieudonneHom W (dualMod W N) (dualMod W M) where
  toFun := fun φ =>
    { toFun := fun x => φ.toFun (f.toFun x)
      map_add := fun x y => by rw [f.map_add, φ.map_add]
      map_smul := fun a x => by rw [f.map_smul, φ.map_smul] }
  map_add := fun _ _ => wLinForm_ext (fun _ => rfl)
  map_smul := fun _ _ => wLinForm_ext (fun _ => rfl)
  map_F := fun φ => wLinForm_ext (fun x => by
    show W.frob (φ.toFun (N.V (f.toFun x))) = W.frob (φ.toFun (f.toFun (M.V x)))
    rw [f.map_V])
  map_V := fun φ => wLinForm_ext (fun x => by
    show W.frobInv (φ.toFun (N.F (f.toFun x))) = W.frobInv (φ.toFun (f.toFun (M.F x)))
    rw [f.map_F])

/-- Direct-sum compatibility: `(M₁ ⊕ M₂)^∨ ≅ M₁^∨ ⊕ M₂^∨`. -/
private def directSumDualIso (M1 M2 : DieudonneMod W) :
    DieudonneIso W (dualMod W (DirectSumMod W M1 M2))
      (DirectSumMod W (dualMod W M1) (dualMod W M2)) where
  toHom :=
    { toFun := fun φ =>
        ( { toFun := fun x1 => φ.toFun (x1, M2.zero)
            map_add := fun x1 y1 => by
              have hp : (M1.add x1 y1, M2.zero) = (DirectSumMod W M1 M2).add (x1, M2.zero) (y1, M2.zero) :=
                Prod.ext rfl (M2.zero_add M2.zero).symm
              exact (congrArg φ.toFun hp).trans (φ.map_add (x1, M2.zero) (y1, M2.zero))
            map_smul := fun a x1 => by
              have hz : M2.smul a M2.zero = M2.zero := by
                have h0 : M2.add (M2.smul a M2.zero) (M2.smul a M2.zero) =
                    M2.add (M2.smul a M2.zero) M2.zero := by
                  rw [← M2.smul_add, M2.zero_add, m_add_zero]
                exact m_add_cancel_left M2 h0
              have hp : (M1.smul a x1, M2.zero) = (DirectSumMod W M1 M2).smul a (x1, M2.zero) :=
                Prod.ext rfl hz.symm
              exact (congrArg φ.toFun hp).trans (φ.map_smul a (x1, M2.zero)) },
          { toFun := fun x2 => φ.toFun (M1.zero, x2)
            map_add := fun x2 y2 => by
              have hp : (M1.zero, M2.add x2 y2) = (DirectSumMod W M1 M2).add (M1.zero, x2) (M1.zero, y2) :=
                Prod.ext (M1.zero_add M1.zero).symm rfl
              exact (congrArg φ.toFun hp).trans (φ.map_add (M1.zero, x2) (M1.zero, y2))
            map_smul := fun a x2 => by
              have hz : M1.smul a M1.zero = M1.zero := by
                have h0 : M1.add (M1.smul a M1.zero) (M1.smul a M1.zero) =
                    M1.add (M1.smul a M1.zero) M1.zero := by
                  rw [← M1.smul_add, M1.zero_add, m_add_zero]
                exact m_add_cancel_left M1 h0
              have hp : (M1.zero, M2.smul a x2) = (DirectSumMod W M1 M2).smul a (M1.zero, x2) :=
                Prod.ext hz.symm rfl
              exact (congrArg φ.toFun hp).trans (φ.map_smul a (M1.zero, x2)) } )
      map_add := fun _ _ => Prod.ext (wLinForm_ext (fun _ => rfl)) (wLinForm_ext (fun _ => rfl))
      map_smul := fun _ _ => Prod.ext (wLinForm_ext (fun _ => rfl)) (wLinForm_ext (fun _ => rfl))
      map_F := fun φ => Prod.ext
        (wLinForm_ext (fun x1 => by
          show W.frob (φ.toFun (M1.V x1, M2.V M2.zero)) = W.frob (φ.toFun (M1.V x1, M2.zero))
          rw [m_V_zero]))
        (wLinForm_ext (fun x2 => by
          show W.frob (φ.toFun (M1.V M1.zero, M2.V x2)) = W.frob (φ.toFun (M1.zero, M2.V x2))
          rw [m_V_zero]))
      map_V := fun φ => Prod.ext
        (wLinForm_ext (fun x1 => by
          show W.frobInv (φ.toFun (M1.F x1, M2.F M2.zero)) = W.frobInv (φ.toFun (M1.F x1, M2.zero))
          rw [m_F_zero]))
        (wLinForm_ext (fun x2 => by
          show W.frobInv (φ.toFun (M1.F M1.zero, M2.F x2)) = W.frobInv (φ.toFun (M1.zero, M2.F x2))
          rw [m_F_zero])) }
  invHom :=
    { toFun := fun (p : WLinForm W M1 × WLinForm W M2) =>
        { toFun := fun (x : M1.El × M2.El) => W.add (p.1.toFun x.1) (p.2.toFun x.2)
          map_add := fun (x y : M1.El × M2.El) => by
            show W.add (p.1.toFun (M1.add x.1 y.1)) (p.2.toFun (M2.add x.2 y.2)) =
              W.add (W.add (p.1.toFun x.1) (p.2.toFun x.2)) (W.add (p.1.toFun y.1) (p.2.toFun y.2))
            rw [p.1.map_add, p.2.map_add, W.add_assoc, W.add_assoc]
            apply congrArg (W.add _)
            rw [← W.add_assoc (p.1.toFun y.1), W.add_comm (p.1.toFun y.1) (p.2.toFun x.2), W.add_assoc]
          map_smul := fun a (x : M1.El × M2.El) => by
            show W.add (p.1.toFun (M1.smul a x.1)) (p.2.toFun (M2.smul a x.2)) =
              W.mul a (W.add (p.1.toFun x.1) (p.2.toFun x.2))
            rw [p.1.map_smul, p.2.map_smul, ← W.left_distrib] }
      map_add := fun p q => wLinForm_ext (fun x => by
        show W.add (W.add (p.1.toFun x.1) (q.1.toFun x.1)) (W.add (p.2.toFun x.2) (q.2.toFun x.2)) =
          W.add (W.add (p.1.toFun x.1) (p.2.toFun x.2)) (W.add (q.1.toFun x.1) (q.2.toFun x.2))
        rw [W.add_assoc, W.add_assoc]
        apply congrArg (W.add _)
        rw [← W.add_assoc (q.1.toFun x.1), W.add_comm (q.1.toFun x.1) (p.2.toFun x.2), W.add_assoc])
      map_smul := fun a p => wLinForm_ext (fun x => by
        show W.add (W.mul a (p.1.toFun x.1)) (W.mul a (p.2.toFun x.2)) =
          W.mul a (W.add (p.1.toFun x.1) (p.2.toFun x.2))
        exact (W.left_distrib a _ _).symm)
      map_F := fun p => wLinForm_ext (fun x => by
        show W.add (W.frob (p.1.toFun (M1.V x.1))) (W.frob (p.2.toFun (M2.V x.2))) =
          W.frob (W.add (p.1.toFun (M1.V x.1)) (p.2.toFun (M2.V x.2)))
        exact (W.frob_add _ _).symm)
      map_V := fun p => wLinForm_ext (fun x => by
        show W.add (W.frobInv (p.1.toFun (M1.F x.1))) (W.frobInv (p.2.toFun (M2.F x.2))) =
          W.frobInv (W.add (p.1.toFun (M1.F x.1)) (p.2.toFun (M2.F x.2)))
        exact (frobInv_add W _ _).symm) }
  left_inv := fun (φ : WLinForm W (DirectSumMod W M1 M2)) => wLinForm_ext (fun (x : M1.El × M2.El) =>
    (φ.map_add (x.1, M2.zero) (M1.zero, x.2)).symm.trans
      (congrArg φ.toFun (Prod.ext (m_add_zero M1 x.1) (M2.zero_add x.2))))
  right_inv := fun (p : WLinForm W M1 × WLinForm W M2) => Prod.ext
    (wLinForm_ext (fun x1 => by
      show W.add (p.1.toFun x1) (p.2.toFun M2.zero) = p.1.toFun x1
      rw [wLinForm_map_zero, w_add_zero]))
    (wLinForm_ext (fun x2 => by
      show W.add (p.1.toFun M1.zero) (p.2.toFun x2) = p.2.toFun x2
      rw [wLinForm_map_zero, W.zero_add]))

end DualConstruction

section Reflexivity

variable (W : WittRing)

private def wSum : {h : Nat} → (Fin h → W.El) → W.El
  | 0, _ => W.zero
  | _ + 1, f => W.add (wSum (fun i => f i.castSucc)) (f (Fin.last _))

private theorem wSum_congr :
    ∀ {h : Nat} {f g : Fin h → W.El}, (∀ i, f i = g i) → wSum W f = wSum W g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, heq => by
    show W.add (wSum W (fun i => f i.castSucc)) (f (Fin.last _)) =
      W.add (wSum W (fun i => g i.castSucc)) (g (Fin.last _))
    rw [wSum_congr (fun i => heq i.castSucc), heq (Fin.last _)]

private theorem wLinForm_map_modSum {M : DieudonneMod W} (φ : WLinForm W M) :
    ∀ {h : Nat} (f : Fin h → M.El),
      φ.toFun (modSum M f) = wSum W (fun i => φ.toFun (f i))
  | 0, _ => wLinForm_map_zero φ
  | _ + 1, f => by
    show φ.toFun (M.add (modSum M (fun i => f i.castSucc)) (f (Fin.last _))) =
      W.add (wSum W (fun i => φ.toFun (f i.castSucc))) (φ.toFun (f (Fin.last _)))
    rw [φ.map_add, wLinForm_map_modSum φ (fun i => f i.castSucc)]

private theorem dualMod_modSum_eval {M : DieudonneMod W} :
    ∀ {h : Nat} (f : Fin h → (dualMod W M).El) (x : M.El),
      (modSum (dualMod W M) f).toFun x = wSum W (fun i => (f i).toFun x)
  | 0, _, _ => rfl
  | _ + 1, f, x => by
    show W.add ((modSum (dualMod W M) (fun i => f i.castSucc)).toFun x) ((f (Fin.last _)).toFun x) =
      W.add (wSum W (fun i => (f i.castSucc).toFun x)) ((f (Fin.last _)).toFun x)
    rw [dualMod_modSum_eval (fun i => f i.castSucc) x]

/-- Canonical evaluation map `M → (M^∨)^∨` as a Dieudonné module morphism. -/
private def evalHom (M : DieudonneMod W) :
    DieudonneHom W M (dualMod W (dualMod W M)) where
  toFun := fun x =>
    { toFun := fun φ => φ.toFun x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  map_add := fun x y => wLinForm_ext (fun φ => φ.map_add x y)
  map_smul := fun a x => wLinForm_ext (fun φ => φ.map_smul a x)
  map_F := fun x => wLinForm_ext (fun φ => by
    show φ.toFun (M.F x) = W.frob (W.frobInv (φ.toFun (M.F x)))
    exact (W.frob_frobInv _).symm)
  map_V := fun x => wLinForm_ext (fun φ => by
    show φ.toFun (M.V x) = W.frobInv (W.frob (φ.toFun (M.V x)))
    exact (W.frobInv_frob _).symm)

/-- Any two-sided function inverse of a `DieudonneHom` is automatically a `DieudonneHom`. -/
private def isoOfBijectiveHom {M N : DieudonneMod W}
    (f : DieudonneHom W M N) (g : N.El → M.El)
    (hl : ∀ x, g (f.toFun x) = x) (hr : ∀ y, f.toFun (g y) = y) :
    DieudonneIso W M N where
  toHom := f
  invHom :=
    { toFun := g
      map_add := fun y1 y2 => by
        rw [← hl (M.add (g y1) (g y2)), f.map_add, hr y1, hr y2]
      map_smul := fun a y => by
        rw [← hl (M.smul a (g y)), f.map_smul, hr y]
      map_F := fun y => by
        rw [← hl (M.F (g y)), f.map_F, hr y]
      map_V := fun y => by
        rw [← hl (M.V (g y)), f.map_V, hr y] }
  left_inv := hl
  right_inv := hr

/-- Reflexivity: `M ≅ (M^∨)^∨` for any finite free Dieudonné module of rank `h`. -/
private def doubleDualIso (M : DieudonneMod W) {h : Nat} (B : FiniteFreeBasis W M h) :
    DieudonneIso W M (dualMod W (dualMod W M)) :=
  isoOfBijectiveHom W (evalHom W M)
    (fun Ψ => modSum M (fun i => M.smul (Ψ.toFun (B.coord i)) (B.basis i)))
    (fun x => B.repr x)
    (fun (Ψ : WLinForm W (dualMod W M)) => wLinForm_ext (fun (φ : WLinForm W M) => by
      let f : Fin h → (dualMod W M).El :=
        fun i => (dualMod W M).smul (φ.toFun (B.basis i)) (B.coord i)
      have hφ : (φ : (dualMod W M).El) = modSum (dualMod W M) f := by
        apply wLinForm_ext
        intro x
        have hev := dualMod_modSum_eval W f x
        have hx : φ.toFun x = φ.toFun (modSum M (fun i => M.smul ((B.coord i).toFun x) (B.basis i))) :=
          congrArg φ.toFun (B.repr x).symm
        refine hx.trans ((wLinForm_map_modSum W φ _).trans ((wSum_congr W fun i => ?_).trans hev.symm))
        exact (φ.map_smul ((B.coord i).toFun x) (B.basis i)).trans (W.mul_comm _ _)
      have hΨ : Ψ.toFun φ = Ψ.toFun (modSum (dualMod W M) f) := congrArg Ψ.toFun hφ
      refine (wLinForm_map_modSum W φ _).trans
        ((wSum_congr W fun i => ?_).trans ((wLinForm_map_modSum W Ψ f).symm.trans hΨ.symm))
      have hsm := Ψ.map_smul (φ.toFun (B.basis i)) (B.coord i)
      exact (φ.map_smul (Ψ.toFun (B.coord i)) (B.basis i)).trans ((W.mul_comm _ _).trans hsm.symm)))

end Reflexivity

section SlopeDuality

variable (W : WittRing)

private theorem iter_FV_eq (M : DieudonneMod W) :
    ∀ (s : Nat) (x : M.El), iter M.F s (iter M.V s x) = M.smul (wPow W W.p s) x
  | 0, x => (M.one_smul x).symm
  | s + 1, x => by
    show M.F (iter M.F s (M.V (iter M.V s x))) = M.smul (W.mul W.p (wPow W W.p s)) x
    have hstep : ∀ k y, M.F (iter M.F k (M.V y)) = M.smul W.p (iter M.F k y) := by
      intro k
      induction k with
      | zero => intro y; exact M.FV_eq y
      | succ k ih =>
        intro y
        show M.F (M.F (iter M.F k (M.V y))) = M.smul W.p (M.F (iter M.F k y))
        rw [ih y, M.F_smul, W.frob_p]
    rw [hstep s (iter M.V s x), iter_FV_eq M s x, ← M.mul_smul]

private theorem smul_wPow_p_cancel (M : DieudonneMod W) (htf : IsPTorsionFree W M) :
    ∀ (r : Nat) {x y : M.El}, M.smul (wPow W W.p r) x = M.smul (wPow W W.p r) y → x = y
  | 0, x, y, h => by
    rw [wPow, M.one_smul, M.one_smul] at h
    exact h
  | r + 1, x, y, h => by
    rw [wPow, M.mul_smul, M.mul_smul] at h
    exact smul_wPow_p_cancel M htf r (htf h)

private theorem iter_dualF_eval (M : DieudonneMod W) :
    ∀ (k : Nat) (φ : WLinForm W M) (x : M.El),
      (iter (dualMod W M).F k φ).toFun x = iter W.frob k (φ.toFun (iter M.V k x))
  | 0, _, _ => rfl
  | k + 1, φ, x => by
    show W.frob ((iter (dualMod W M).F k φ).toFun (M.V x)) =
      W.frob (iter W.frob k (φ.toFun (M.V (iter M.V k x))))
    rw [iter_dualF_eval M k φ (M.V x)]
    have hV : ∀ n y, iter M.V n (M.V y) = M.V (iter M.V n y) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro y
        show M.V (iter M.V n (M.V y)) = M.V (M.V (iter M.V n y))
        rw [ih y]
    rw [hV k x]

private theorem iter_dualV_eval (M : DieudonneMod W) :
    ∀ (k : Nat) (φ : WLinForm W M) (x : M.El),
      (iter (dualMod W M).V k φ).toFun x = iter W.frobInv k (φ.toFun (iter M.F k x))
  | 0, _, _ => rfl
  | k + 1, φ, x => by
    show W.frobInv ((iter (dualMod W M).V k φ).toFun (M.F x)) =
      W.frobInv (iter W.frobInv k (φ.toFun (M.F (iter M.F k x))))
    rw [iter_dualV_eval M k φ (M.F x)]
    have hF : ∀ n y, iter M.F n (M.F y) = M.F (iter M.F n y) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro y
        show M.F (iter M.F n (M.F y)) = M.F (M.F (iter M.F n y))
        rw [ih y]
    rw [hF k x]

/-- Slope / Newton-polygon duality law for `p`-torsion-free `F`-isoclinic modules. -/
private theorem isoclinic_duality (M : DieudonneMod W) (r s : Nat) (hrs : r ≤ s)
    (htf : IsPTorsionFree W M) (hF : IsFIsoclinic W M r s) :
    IsVIsoclinic W M (s - r) s ∧
    IsFIsoclinic W (dualMod W M) (s - r) s ∧
    IsVIsoclinic W (dualMod W M) r s := by
  obtain ⟨u, uInv, hu_left, hu_right, hu_add, hu_smul, hFs⟩ := hF
  have huInv_add : ∀ x y, uInv (M.add x y) = M.add (uInv x) (uInv y) := by
    intro x y
    rw [← hu_left (M.add (uInv x) (uInv y)), hu_add, hu_right, hu_right]
  have huInv_smul : ∀ a x, uInv (M.smul a x) = M.smul (iter W.frobInv s a) (uInv x) := by
    intro a x
    rw [← hu_left (M.smul (iter W.frobInv s a) (uInv x)), hu_smul,
      iter_frob_frobInv W s a, hu_right]
  have hVs : ∀ x, iter M.V s x = M.smul (wPow W W.p (s - r)) (uInv x) := by
    intro x
    have h1 : M.smul (wPow W W.p r) (u (iter M.V s x)) =
        M.smul (wPow W W.p r) (M.smul (wPow W W.p (s - r)) x) := by
      rw [← hFs (iter M.V s x), iter_FV_eq W M s x, ← M.mul_smul,
        ← wPow_add W W.p r (s - r), Nat.add_sub_of_le hrs]
    have h2 : u (iter M.V s x) = M.smul (wPow W W.p (s - r)) x :=
      smul_wPow_p_cancel W M htf r h1
    have h3 := congrArg uInv h2
    rw [hu_left, huInv_smul, iter_frobInv_wPow_p W s (s - r)] at h3
    exact h3
  let uDual : WLinForm W M → WLinForm W M := fun φ =>
    { toFun := fun x => iter W.frob s (φ.toFun (uInv x))
      map_add := fun x y => by rw [huInv_add, φ.map_add, iter_frob_add]
      map_smul := fun a x => by
        rw [huInv_smul, φ.map_smul, iter_frob_mul, iter_frob_frobInv] }
  let uDualInv : WLinForm W M → WLinForm W M := fun φ =>
    { toFun := fun x => iter W.frobInv s (φ.toFun (u x))
      map_add := fun x y => by rw [hu_add, φ.map_add, iter_frobInv_add]
      map_smul := fun a x => by
        rw [hu_smul, φ.map_smul, iter_frobInv_mul, iter_frobInv_frob] }
  have hd_left : ∀ φ, uDualInv (uDual φ) = φ := fun φ => wLinForm_ext (fun x => by
    show iter W.frobInv s (iter W.frob s (φ.toFun (uInv (u x)))) = φ.toFun x
    rw [iter_frobInv_frob, hu_left])
  have hd_right : ∀ φ, uDual (uDualInv φ) = φ := fun φ => wLinForm_ext (fun x => by
    show iter W.frob s (iter W.frobInv s (φ.toFun (u (uInv x)))) = φ.toFun x
    rw [iter_frob_frobInv, hu_right])
  refine ⟨⟨uInv, u, hu_right, hu_left, huInv_add, huInv_smul, hVs⟩, ?_, ?_⟩
  · refine ⟨uDual, uDualInv, hd_left, hd_right,
      fun φ ψ => wLinForm_ext (fun x => iter_frob_add W s _ _),
      fun a φ => wLinForm_ext (fun x => iter_frob_mul W s _ _),
      fun φ => wLinForm_ext (fun x => ?_)⟩
    rw [iter_dualF_eval W M s φ x, hVs x, φ.map_smul, iter_frob_mul, iter_frob_wPow_p]
    rfl
  · refine ⟨uDualInv, uDual, hd_right, hd_left,
      fun φ ψ => wLinForm_ext (fun x => iter_frobInv_add W s _ _),
      fun a φ => wLinForm_ext (fun x => iter_frobInv_mul W s _ _),
      fun φ => wLinForm_ext (fun x => ?_)⟩
    rw [iter_dualV_eval W M s φ x, hFs x, φ.map_smul, iter_frobInv_mul, iter_frobInv_wPow_p]
    rfl

end SlopeDuality

private theorem main_proof :
    ∀ (W : WittRing),
      ∃ (dualMod : DieudonneMod W → DieudonneMod W)
        (toForm : ∀ M, (dualMod M).El → WLinForm W M)
        (ofForm : ∀ M, WLinForm W M → (dualMod M).El)
        (dualHom : ∀ {M N : DieudonneMod W},
          DieudonneHom W M N → DieudonneHom W (dualMod N) (dualMod M)),
        (∀ M φ, toForm M (ofForm M φ) = φ) ∧
        (∀ M ψ, ofForm M (toForm M ψ) = ψ) ∧
        (∀ M φ x, (toForm M ((dualMod M).F (ofForm M φ))).toFun x = W.frob (φ.toFun (M.V x))) ∧
        (∀ M φ x, (toForm M ((dualMod M).V (ofForm M φ))).toFun x = W.frobInv (φ.toFun (M.F x))) ∧
        (∀ M N (f : DieudonneHom W M N) φ x,
          (toForm M ((dualHom f).toFun (ofForm N φ))).toFun x = φ.toFun (f.toFun x)) ∧
        (∀ M1 M2 : DieudonneMod W,
          Nonempty (DieudonneIso W (dualMod (DirectSumMod W M1 M2))
            (DirectSumMod W (dualMod M1) (dualMod M2)))) ∧
        (∀ (M : DieudonneMod W) (h : Nat),
          FiniteFreeBasis W M h → Nonempty (DieudonneIso W M (dualMod (dualMod M)))) ∧
        (∀ (M : DieudonneMod W) (r s : Nat), r ≤ s →
          IsPTorsionFree W M → IsFIsoclinic W M r s →
            IsVIsoclinic W M (s - r) s ∧
            IsFIsoclinic W (dualMod M) (s - r) s ∧
            IsVIsoclinic W (dualMod M) r s) := fun W =>
  ⟨dualMod W, fun _ => id, fun _ => id, @dualHom W,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ _ => rfl,
    fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun M1 M2 => ⟨directSumDualIso W M1 M2⟩,
    fun M _ B => ⟨doubleDualIso W M B⟩,
    fun M r s hrs htf hF => isoclinic_duality W M r s hrs htf hF⟩

end OMA.S_mo_507986

theorem OMA.solution : type_of% @OMA.S_mo_507986.main :=
  OMA.S_mo_507986.main_proof
