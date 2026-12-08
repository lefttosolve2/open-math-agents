import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Sequences in non-abelian group cohomology

Source: https://mathoverflow.net/questions/317033

Let `k` be a finite field of order `q`, let `k_E = k((X))` be its field of formal Laurent series,
fix a separable closure `k_E^sep`, and let `G = Gal(k_E^sep | k_E)` be the absolute Galois group
equipped with the Krull topology. Viewing `k` as carrying the trivial `G`-action, consider the
central short exact sequence of finite discrete trivial `G`-modules
`1 → kˣ → GL_n(k) → PGL_n(k) → 1`
and the induced non-abelian cohomology connecting map
`Δ : H¹(G, PGL_n(k)) → H²(G, kˣ)`.

The question asks whether, for `n = q - 1`, the connecting map
`Δ : H¹(G, PGL_n(k)) → H²(G, kˣ)` is surjective.
-/

namespace OMA.S_mo_317033

/-- The absolute Galois group `G = Gal(k((X))^sep | k((X)))`, equipped with its Krull topology. -/
abbrev AbsGal (k : Type*) [Field k] : Type _ :=
  SeparableClosure (LaurentSeries k) ≃ₐ[LaurentSeries k] SeparableClosure (LaurentSeries k)

/-- The canonical central embedding `kˣ →* GL_n(k)` sending `a` to the scalar matrix `a • 1`. -/
def scalarHom (k : Type*) [Field k] (n : ℕ) :
    kˣ →* Matrix.GeneralLinearGroup (Fin n) k :=
  Units.map (Matrix.scalar (Fin n)).toMonoidHom

/-- The central normal subgroup of invertible scalar matrices `kˣ ⊆ GL_n(k)`. -/
def scalarSubgroup (k : Type*) [Field k] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) k) :=
  (scalarHom k n).range

instance scalarSubgroup_normal (k : Type*) [Field k] (n : ℕ) :
    (scalarSubgroup k n).Normal :=
  ⟨fun _ hx g =>
    Exists.elim hx fun a ha =>
      ⟨a,
        ((congrArg (fun y => g * y * g⁻¹) ha.symm).trans
          ((congrArg (· * g⁻¹)
              (Units.ext (Matrix.scalar_commute (a : k)
                (fun b => mul_comm (a : k) b) g.1).eq).symm).trans
            (mul_inv_cancel_right (scalarHom k n a) g))).symm⟩⟩

/-- The projective general linear group `PGL_n(k) = GL_n(k) / kˣ`. -/
abbrev PGL (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Matrix.GeneralLinearGroup (Fin n) k ⧸ scalarSubgroup k n

/-- Continuous 1-cocycles `G → PGL_n(k)` for the trivial `G`-action (discrete `PGL_n(k)`). -/
def Z1PGL (k : Type*) [Field k] (n : ℕ) : Type _ :=
  { c : AbsGal k → PGL k n //
      IsLocallyConstant c ∧ ∀ σ τ : AbsGal k, c (σ * τ) = c σ * c τ }

/-- Cohomology equivalence on `Z¹(G, PGL_n(k))` (conjugation by `PGL_n(k)`). -/
def H1Rel (k : Type*) [Field k] (n : ℕ) (c₁ c₂ : Z1PGL k n) : Prop :=
  ∃ u : PGL k n, ∀ σ : AbsGal k, c₂.1 σ = u * c₁.1 σ * u⁻¹

/-- The first continuous non-abelian Galois cohomology set `H¹(G, PGL_n(k))`. -/
def H1PGL (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Quot (H1Rel k n)

/-- Continuous 2-cocycles `G × G → kˣ` for the trivial `G`-action (discrete `kˣ`). -/
def Z2Units (k : Type*) [Field k] : Type _ :=
  { f : AbsGal k → AbsGal k → kˣ //
      IsLocallyConstant (Function.uncurry f) ∧
        ∀ ρ σ τ : AbsGal k, f σ τ * f ρ (σ * τ) = f (ρ * σ) τ * f ρ σ }

/-- The 2-coboundary `(σ, τ) ↦ b(σ) b(τ) b(στ)⁻¹` of a 1-cochain `b : G → kˣ`. -/
noncomputable def coboundary2 {k : Type*} [Field k]
    (b : AbsGal k → kˣ) (σ τ : AbsGal k) : kˣ :=
  b σ * b τ * (b (σ * τ))⁻¹

/-- Cohomology equivalence on `Z²(G, kˣ)` (multiplication by a continuous 2-coboundary). -/
def H2Rel (k : Type*) [Field k] (f₁ f₂ : Z2Units k) : Prop :=
  ∃ b : AbsGal k → kˣ, IsLocallyConstant b ∧
    ∀ σ τ : AbsGal k, f₂.1 σ τ = f₁.1 σ τ * coboundary2 b σ τ

/-- The second continuous Galois cohomology group `H²(G, kˣ)`. -/
def H2Units (k : Type*) [Field k] : Type _ :=
  Quot (H2Rel k)

/-- Canonical set-theoretic section `PGL_n(k) → GL_n(k)` of the quotient projection. -/
noncomputable def pglSection (k : Type*) [Field k] (n : ℕ) (x : PGL k n) :
    { g : Matrix.GeneralLinearGroup (Fin n) k //
        QuotientGroup.mk' (scalarSubgroup k n) g = x } :=
  ⟨Classical.choose (QuotientGroup.mk_surjective x),
   Classical.choose_spec (QuotientGroup.mk_surjective x)⟩

/-- Scalar factor set `(σ, τ) ↦ s(σ) s(τ) s(στ)⁻¹ ∈ kˣ` of the lifted 1-cocycle `s = sec ∘ c`. -/
noncomputable def factorSet (k : Type*) [Field k] (n : ℕ) (c : Z1PGL k n) (σ τ : AbsGal k) :
    { a : kˣ //
        scalarHom k n a =
          (pglSection k n (c.1 σ)).1 * (pglSection k n (c.1 τ)).1 *
            ((pglSection k n (c.1 (σ * τ))).1)⁻¹ } :=
  let π := QuotientGroup.mk' (scalarSubgroup k n)
  let s := fun ρ => (pglSection k n (c.1 ρ)).1
  let hs := fun ρ => (pglSection k n (c.1 ρ)).2
  let hm : s σ * s τ * (s (σ * τ))⁻¹ ∈ scalarSubgroup k n :=
    (QuotientGroup.eq_one_iff _).mp
      ((map_mul π (s σ * s τ) (s (σ * τ))⁻¹).trans
        ((congrArg₂ (· * ·)
            ((map_mul π (s σ) (s τ)).trans
              ((congrArg₂ (· * ·) (hs σ) (hs τ)).trans (c.2.2 σ τ).symm))
            ((map_inv π (s (σ * τ))).trans (congrArg Inv.inv (hs (σ * τ))))).trans
          (mul_inv_cancel (c.1 (σ * τ)))))
  ⟨Classical.choose hm, Classical.choose_spec hm⟩

/-- The connecting 2-cocycle `(σ, τ) ↦ s(σ) s(τ) s(στ)⁻¹ ∈ kˣ` in `Z²(G, kˣ)` attached to a
continuous 1-cocycle `c ∈ Z¹(G, PGL_n(k))`. -/
noncomputable def connectingCocycle (k : Type*) [Field k] (n : ℕ) (hn : 0 < n)
    (c : Z1PGL k n) : Z2Units k :=
  let sec : PGL k n → Matrix.GeneralLinearGroup (Fin n) k := fun x => (pglSection k n x).1
  let s : AbsGal k → Matrix.GeneralLinearGroup (Fin n) k := fun σ => sec (c.1 σ)
  let f : AbsGal k → AbsGal k → kˣ := fun σ τ => (factorSet k n c σ τ).1
  let hf : ∀ σ τ, scalarHom k n (f σ τ) = s σ * s τ * (s (σ * τ))⁻¹ :=
    fun σ τ => (factorSet k n c σ τ).2
  let hmul : ∀ σ τ, s σ * s τ = scalarHom k n (f σ τ) * s (σ * τ) :=
    fun σ τ => eq_mul_of_mul_inv_eq (hf σ τ).symm
  let hcomm : ∀ (a : kˣ) (g : Matrix.GeneralLinearGroup (Fin n) k),
      scalarHom k n a * g = g * scalarHom k n a :=
    fun a g => Units.ext (Matrix.scalar_commute (a : k) (fun b => mul_comm (a : k) b) g.1)
  let hinj : Function.Injective (scalarHom k n) :=
    let i₀ : Fin n := ⟨0, hn⟩
    fun a b hab =>
      Units.ext
        ((Matrix.diagonal_apply_eq (fun _ : Fin n => (a : k)) i₀).symm.trans
          ((congrArg (fun M : Matrix (Fin n) (Fin n) k => M i₀ i₀)
              (congrArg Units.val hab)).trans
            (Matrix.diagonal_apply_eq (fun _ : Fin n => (b : k)) i₀)))
  let hc₁ : IsLocallyConstant (fun p : AbsGal k × AbsGal k => c.1 p.1) :=
    c.2.1.comp_continuous continuous_fst
  let hc₂ : IsLocallyConstant (fun p : AbsGal k × AbsGal k => c.1 p.2) :=
    c.2.1.comp_continuous continuous_snd
  let hc₁₂ : IsLocallyConstant (fun p : AbsGal k × AbsGal k => c.1 (p.1 * p.2)) :=
    c.2.1.comp_continuous continuous_mul
  ⟨f,
   (IsLocallyConstant.iff_eventually_eq _).mpr fun p =>
     ((IsLocallyConstant.iff_eventually_eq _).mp hc₁ p).mp
       (((IsLocallyConstant.iff_eventually_eq _).mp hc₂ p).mp
         (((IsLocallyConstant.iff_eventually_eq _).mp hc₁₂ p).mono fun q h12 h2 h1 =>
           hinj ((hf q.1 q.2).trans
             ((congrArg₂ (· * ·)
                 (congrArg₂ (· * ·) (congrArg sec h1) (congrArg sec h2))
                 (congrArg (fun x => (sec x)⁻¹) h12)).trans
               (hf p.1 p.2).symm)))),
   fun ρ σ τ =>
     hinj
       (mul_right_cancel (b := s (ρ * σ * τ))
         (((congrArg (· * s (ρ * σ * τ))
               (map_mul (scalarHom k n) (f σ τ) (f ρ (σ * τ)))).trans
             ((mul_assoc (scalarHom k n (f σ τ)) (scalarHom k n (f ρ (σ * τ)))
                 (s (ρ * σ * τ))).trans
               ((congrArg (scalarHom k n (f σ τ) * ·)
                   ((congrArg (scalarHom k n (f ρ (σ * τ)) * ·)
                       (congrArg s (mul_assoc ρ σ τ))).trans
                     (hmul ρ (σ * τ)).symm)).trans
                 (((mul_assoc (scalarHom k n (f σ τ)) (s ρ) (s (σ * τ))).symm.trans
                     (congrArg (· * s (σ * τ)) (hcomm (f σ τ) (s ρ)))).trans
                   ((mul_assoc (s ρ) (scalarHom k n (f σ τ)) (s (σ * τ))).trans
                     ((congrArg (s ρ * ·) (hmul σ τ).symm).trans
                       (mul_assoc (s ρ) (s σ) (s τ)).symm)))))).trans
           ((congrArg (· * s τ) (hmul ρ σ)).trans
             ((mul_assoc (scalarHom k n (f ρ σ)) (s (ρ * σ)) (s τ)).trans
               ((congrArg (scalarHom k n (f ρ σ) * ·) (hmul (ρ * σ) τ)).trans
                 ((mul_assoc (scalarHom k n (f ρ σ))
                     (scalarHom k n (f (ρ * σ) τ)) (s (ρ * σ * τ))).symm.trans
                   (congrArg (· * s (ρ * σ * τ))
                     ((map_mul (scalarHom k n) (f ρ σ) (f (ρ * σ) τ)).symm.trans
                       (congrArg (scalarHom k n)
                         (mul_comm (f ρ σ) (f (ρ * σ) τ)))))))))))⟩

/-- The non-abelian Galois cohomology connecting map `Δ : H¹(G, PGL_n(k)) → H²(G, kˣ)` induced by
the central short exact sequence `1 → kˣ → GL_n(k) → PGL_n(k) → 1` of trivial `G`-modules. -/
noncomputable def connectingMap (k : Type*) [Field k] (n : ℕ) (hn : 0 < n) :
    H1PGL k n → H2Units k :=
  Quot.lift (fun c => Quot.mk (H2Rel k) (connectingCocycle k n hn c)) fun c₁ c₂ h =>
    Quot.sound
      (let π := QuotientGroup.mk' (scalarSubgroup k n)
       let sec : PGL k n → Matrix.GeneralLinearGroup (Fin n) k :=
         fun x => (pglSection k n x).1
       let hsec : ∀ x : PGL k n, π (sec x) = x :=
         fun x => (pglSection k n x).2
       let hcomm : ∀ (a : kˣ) (g : Matrix.GeneralLinearGroup (Fin n) k),
           scalarHom k n a * g = g * scalarHom k n a :=
         fun a g => Units.ext (Matrix.scalar_commute (a : k) (fun b => mul_comm (a : k) b) g.1)
       let hinj : Function.Injective (scalarHom k n) :=
         let i₀ : Fin n := ⟨0, hn⟩
         fun a b hab =>
           Units.ext
             ((Matrix.diagonal_apply_eq (fun _ : Fin n => (a : k)) i₀).symm.trans
               ((congrArg (fun M : Matrix (Fin n) (Fin n) k => M i₀ i₀)
                   (congrArg Units.val hab)).trans
                 (Matrix.diagonal_apply_eq (fun _ : Fin n => (b : k)) i₀)))
       let f₁ : AbsGal k → AbsGal k → kˣ := fun σ τ => (factorSet k n c₁ σ τ).1
       let hf₁ : ∀ σ τ,
           scalarHom k n (f₁ σ τ) = sec (c₁.1 σ) * sec (c₁.1 τ) * (sec (c₁.1 (σ * τ)))⁻¹ :=
         fun σ τ => (factorSet k n c₁ σ τ).2
       let hf₂ : ∀ σ τ,
           scalarHom k n ((factorSet k n c₂ σ τ).1) =
             sec (c₂.1 σ) * sec (c₂.1 τ) * (sec (c₂.1 (σ * τ)))⁻¹ :=
         fun σ τ => (factorSet k n c₂ σ τ).2
       Exists.elim h fun u hu =>
         let U : Matrix.GeneralLinearGroup (Fin n) k := sec u
         let s' : AbsGal k → Matrix.GeneralLinearGroup (Fin n) k :=
           fun σ => U * sec (c₁.1 σ) * U⁻¹
         let hmem : ∀ σ, sec (c₂.1 σ) * (s' σ)⁻¹ ∈ scalarSubgroup k n := fun σ =>
           (QuotientGroup.eq_one_iff _).mp
             ((map_mul π (sec (c₂.1 σ)) (s' σ)⁻¹).trans
               ((congrArg₂ (· * ·)
                   ((hsec (c₂.1 σ)).trans (hu σ))
                   ((map_inv π (s' σ)).trans
                     (congrArg Inv.inv
                       ((map_mul π (U * sec (c₁.1 σ)) U⁻¹).trans
                         (congrArg₂ (· * ·)
                           ((map_mul π U (sec (c₁.1 σ))).trans
                             (congrArg₂ (· * ·) (hsec u) (hsec (c₁.1 σ))))
                           ((map_inv π U).trans (congrArg Inv.inv (hsec u)))))))).trans
                 (mul_inv_cancel (u * c₁.1 σ * u⁻¹))))
         let b : AbsGal k → kˣ := fun σ => Classical.choose (hmem σ)
         let hb : ∀ σ, sec (c₂.1 σ) = scalarHom k n (b σ) * s' σ :=
           fun σ => eq_mul_of_mul_inv_eq (Classical.choose_spec (hmem σ)).symm
         let hs'_mul : ∀ σ τ, s' σ * s' τ = scalarHom k n (f₁ σ τ) * s' (σ * τ) := fun σ τ =>
           (mul_assoc (U * sec (c₁.1 σ)) U⁻¹ (U * sec (c₁.1 τ) * U⁻¹)).trans
             ((congrArg ((U * sec (c₁.1 σ)) * ·)
                 ((mul_assoc U⁻¹ (U * sec (c₁.1 τ)) U⁻¹).symm.trans
                   (congrArg (· * U⁻¹) (inv_mul_cancel_left U (sec (c₁.1 τ)))))).trans
               (((mul_assoc (U * sec (c₁.1 σ)) (sec (c₁.1 τ)) U⁻¹).symm.trans
                   (congrArg (· * U⁻¹)
                     ((mul_assoc U (sec (c₁.1 σ)) (sec (c₁.1 τ))).trans
                       ((congrArg (U * ·) (eq_mul_of_mul_inv_eq (hf₁ σ τ).symm)).trans
                         (((mul_assoc U (scalarHom k n (f₁ σ τ))
                               (sec (c₁.1 (σ * τ)))).symm.trans
                             (congrArg (· * sec (c₁.1 (σ * τ)))
                               (hcomm (f₁ σ τ) U).symm)).trans
                           (mul_assoc (scalarHom k n (f₁ σ τ))
                             U (sec (c₁.1 (σ * τ))))))))).trans
                 (mul_assoc (scalarHom k n (f₁ σ τ))
                   (U * sec (c₁.1 (σ * τ))) U⁻¹)))
         ⟨b,
          (IsLocallyConstant.iff_eventually_eq _).mpr fun σ =>
            ((IsLocallyConstant.iff_eventually_eq _).mp c₁.2.1 σ).mp
              (((IsLocallyConstant.iff_eventually_eq _).mp c₂.2.1 σ).mono fun τ h2 h1 =>
                hinj ((Classical.choose_spec (hmem τ)).trans
                  ((congrArg₂ (· * ·) (congrArg sec h2)
                      (congrArg (fun x => (U * sec x * U⁻¹)⁻¹) h1)).trans
                    (Classical.choose_spec (hmem σ)).symm))),
          fun σ τ =>
            hinj
              (mul_right_cancel (b := sec (c₂.1 (σ * τ)))
                ((eq_mul_of_mul_inv_eq (hf₂ σ τ).symm).symm.trans
                  (((congrArg₂ (· * ·) (hb σ) (hb τ)).trans
                      ((mul_assoc (scalarHom k n (b σ)) (s' σ)
                          (scalarHom k n (b τ) * s' τ)).trans
                        ((congrArg (scalarHom k n (b σ) * ·)
                            (((mul_assoc (s' σ) (scalarHom k n (b τ)) (s' τ)).symm.trans
                                (congrArg (· * s' τ) (hcomm (b τ) (s' σ)).symm)).trans
                              ((mul_assoc (scalarHom k n (b τ)) (s' σ) (s' τ)).trans
                                (congrArg (scalarHom k n (b τ) * ·) (hs'_mul σ τ))))).trans
                          (((mul_assoc (scalarHom k n (b σ)) (scalarHom k n (b τ))
                                (scalarHom k n (f₁ σ τ) * s' (σ * τ))).symm.trans
                              (congrArg (· * (scalarHom k n (f₁ σ τ) * s' (σ * τ)))
                                (map_mul (scalarHom k n) (b σ) (b τ)).symm)).trans
                            (((mul_assoc (scalarHom k n (b σ * b τ))
                                  (scalarHom k n (f₁ σ τ)) (s' (σ * τ))).symm.trans
                                (congrArg (· * s' (σ * τ))
                                  (map_mul (scalarHom k n) (b σ * b τ) (f₁ σ τ)).symm)).trans
                              (congrArg (scalarHom k n (b σ * b τ * f₁ σ τ) * ·)
                                (eq_inv_mul_of_mul_eq (hb (σ * τ)).symm))))))).trans
                    ((mul_assoc (scalarHom k n (b σ * b τ * f₁ σ τ))
                        (scalarHom k n (b (σ * τ)))⁻¹ (sec (c₂.1 (σ * τ)))).symm.trans
                      (congrArg (· * sec (c₂.1 (σ * τ)))
                        ((congrArg (scalarHom k n (b σ * b τ * f₁ σ τ) * ·)
                            (map_inv (scalarHom k n) (b (σ * τ))).symm).trans
                          ((map_mul (scalarHom k n) (b σ * b τ * f₁ σ τ)
                              (b (σ * τ))⁻¹).symm.trans
                            (congrArg (scalarHom k n)
                              ((congrArg (· * (b (σ * τ))⁻¹)
                                  (mul_comm (b σ * b τ) (f₁ σ τ))).trans
                                (mul_assoc (f₁ σ τ) (b σ * b τ)
                                  (b (σ * τ))⁻¹))))))))))⟩)

theorem main :
    ∀ (k : Type) [Field k] [Fintype k],
      Function.Surjective
        (connectingMap k (Fintype.card k - 1)
          (Nat.sub_pos_of_lt Fintype.one_lt_card)) := by
  sorry

end OMA.S_mo_317033
