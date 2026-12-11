import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# MathOverflow 372270: Bimodule Ext for Dynkin path algebras

For the path algebra `A = KQ` of a finite connected Dynkin quiver `Q` over a field `K` and its
enveloping algebra `B = Aᵐᵒᵖ ⊗[K] A`, with `g_M = inf { i | Ext^i_B(M, B) ≠ 0 }` and
`W(M) = D Ext^{g_M}_B(M, B)`, there exist `l ≥ 0` and `m ≥ 1` with `W^l(A) ≅ W^{l+m}(A)`.
-/

namespace OMA.S_mo_372270

/-- Bundled directed path `(u, v, p)` in a quiver on `V`. -/
abbrev QuiverPath (V : Type) [Quiver.{1} V] : Type 1 := Σ u v : V, Quiver.Path u v

/-- Path algebra `KQ` of a quiver on `V` over `K`. -/
structure PathAlgebra (K V : Type) [Field K] [Quiver.{1} V] : Type 1 where
  /-- Finitely supported path coefficients. -/
  coeff : QuiverPath V →₀ K

/-- Concatenation of `p : u ⇝ v` with `q : v' ⇝ w` along `v = v'`. -/
def pathCompEq {V : Type} [Quiver.{1} V] {u v v' w : V} (p : Quiver.Path u v) (h : v = v')
    (q : Quiver.Path v' w) : Quiver.Path u w :=
  match v', h, q with | _, rfl, q => p.comp q

/-- Product of two basis paths in `QuiverPath V →₀ K`. -/
noncomputable def pathBasisMul (K V : Type) [Field K] [DecidableEq V] [Quiver.{1} V]
    (p q : QuiverPath V) : QuiverPath V →₀ K :=
  if h : p.2.1 = q.1 then Finsupp.single ⟨p.1, q.2.1, pathCompEq p.2.2 h q.2.2⟩ 1 else 0

/-- `K`-bilinear path multiplication on `QuiverPath V →₀ K`. -/
noncomputable def pathMulBilin (K V : Type) [Field K] [DecidableEq V] [Quiver.{1} V] :
    (QuiverPath V →₀ K) →ₗ[K] (QuiverPath V →₀ K) →ₗ[K] QuiverPath V →₀ K :=
  Finsupp.linearCombination K fun p => Finsupp.linearCombination K fun q => pathBasisMul K V p q

/-- Ring structure on `PathAlgebra K V` by path concatenation. -/
noncomputable instance instRingPathAlgebra (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : Ring (PathAlgebra K V) :=
  let Q := QuiverPath V; let A := PathAlgebra K V; let m := pathMulBilin K V
  let s (a : Q) := Finsupp.single a (1 : K); let c {a b} (h : a = b) := congr_arg PathAlgebra.mk h
  let f1 {X : Type 1} [AddCommMonoid X] [Module K X] (g : Q → X) (a : Q) :
      Finsupp.linearCombination K g (s a) = g a :=
    (Finsupp.linearCombination_single (R := K) (1 : K) a).trans (one_smul K _)
  let h1 (a b : Q) : m (s a) (s b) = pathBasisMul K V a b :=
    (LinearMap.congr_fun (f1 _ a) (s b)).trans (f1 _ b)
  let e1 {f g : (Q →₀ K) →ₗ[K] Q →₀ K} (h : ∀ a, f (s a) = g (s a)) :=
    LinearMap.congr_fun (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a))
  let P {d e f} (x : Quiver.Path d e) (y : Quiver.Path e f) :
      m (s ⟨d, e, x⟩) (s ⟨e, f, y⟩) = s ⟨d, f, x.comp y⟩ := (h1 _ _).trans (dif_pos rfl)
  let N (x y : Q) (h : x.2.1 ≠ y.1) : m (s x) (s y) = 0 := (h1 x y).trans (dif_neg h)
  let _ : Zero A := ⟨⟨0⟩⟩; let _ : Add A := ⟨fun a b => ⟨a.1 + b.1⟩⟩; let _ : Neg A := ⟨(⟨-·.1⟩)⟩
  let _ : Sub A := ⟨fun a b => ⟨a.1 - b.1⟩⟩; let _ : SMul ℕ A := ⟨fun n a => ⟨n • a.1⟩⟩
  let _ : SMul ℤ A := ⟨fun z a => ⟨z • a.1⟩⟩
  { Function.Injective.addCommGroup (M₁ := A) PathAlgebra.coeff (fun ⟨_⟩ ⟨_⟩ => c)
      rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) with
    one := ⟨Finset.univ.sum fun v : V => s ⟨v, v, .nil⟩⟩, mul x y := ⟨m x.1 y.1⟩
    zero_mul x := c (LinearMap.congr_fun (map_zero m) x.1), mul_zero x := c (map_zero (m x.1))
    left_distrib x y z := c (map_add (m x.1) y.1 z.1)
    right_distrib x y z := c (LinearMap.congr_fun (map_add m x.1 y.1) z.1)
    mul_assoc x y z := c (e1 (f := (m.flip z.1).comp (m.flip y.1)) (g := m.flip (m y.1 z.1))
      (fun ⟨u, v, p⟩ => let a : Q := ⟨u, v, p⟩
        e1 (f := (m.flip z.1).comp (m (s a))) (g := (m (s a)).comp (m.flip z.1)) (fun ⟨u', v', q⟩ =>
          e1 (f := m (m (s a) (s ⟨u', v', q⟩))) (g := (m (s a)).comp (m (s ⟨u', v', q⟩)))
            (fun ⟨u'', v'', r⟩ =>
              (if g1 : v = u' then match u', q, g1 with
              | _, q, rfl => if g2 : v' = u'' then match u'', r, g2 with
                | _, r, rfl => ((congr_arg (m · (s ⟨v', v'', r⟩)) (P p q)).trans ((P _ r).trans
                    (congr_arg (s ⟨u, v'', ·⟩) (p.comp_assoc q r)))).trans
                    ((congr_arg (m (s a)) (P q r)).trans (P p (q.comp r))).symm
                else ((congr_arg (m · (s ⟨u'', v'', r⟩)) (P p q)).trans (N ⟨u, v', _⟩ _ g2)).trans
                  ((congr_arg (m (s a)) (N ⟨v, v', q⟩ _ g2)).trans (map_zero _)).symm
              else ((congr_arg (m · (s ⟨u'', v'', r⟩)) (N a ⟨u', v', q⟩ g1)).trans
                (LinearMap.congr_fun (map_zero m) _)).trans (if g2 : v' = u'' then match u'', r, g2
                with | _, r, rfl => ((congr_arg (m (s a)) (P q r)).trans (N a ⟨u', v'', _⟩ g1)).symm
                else ((congr_arg (m (s a)) (N ⟨u', v', q⟩ _ g2)).trans (map_zero _)).symm) :
                m (m (s a) (s ⟨u', v', q⟩)) (s ⟨u'', v'', r⟩) =
                  m (s a) (m (s ⟨u', v', q⟩) (s ⟨u'', v'', r⟩)))) z.1) y.1) x.1)
    one_mul x := c (e1 (f := m (Finset.univ.sum fun v : V => s ⟨v, v, .nil⟩)) (g := .id)
      (fun ⟨u, w, q⟩ => ((LinearMap.congr_fun (map_sum m _ _) (s ⟨u, w, q⟩)).trans
        ((LinearMap.sum_apply _ _ _).trans ((Finset.sum_congr rfl fun v _ =>
          h1 ⟨v, v, .nil⟩ ⟨u, w, q⟩).trans (Finset.sum_eq_single u (fun _ _ h => dif_neg h)
            fun h => (h (Finset.mem_univ u)).elim)))).trans
        ((dif_pos rfl).trans (congr_arg (s ⟨u, w, ·⟩) q.nil_comp))) x.1)
    mul_one x := c (e1 (f := m.flip (Finset.univ.sum fun v : V => s ⟨v, v, .nil⟩)) (g := .id)
      (fun ⟨u, w, r⟩ => ((map_sum (m (s ⟨u, w, r⟩)) _ _).trans ((Finset.sum_congr rfl fun v _ =>
        h1 ⟨u, w, r⟩ ⟨v, v, .nil⟩).trans (Finset.sum_eq_single w (fun _ _ h => dif_neg h.symm)
          fun h => (h (Finset.mem_univ w)).elim))).trans
        ((dif_pos rfl).trans (congr_arg (s ⟨u, w, ·⟩) r.comp_nil))) x.1) }

/-- `K`-module structure on `PathAlgebra K V`. -/
noncomputable instance instModulePathAlgebra (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : Module K (PathAlgebra K V) :=
  let _ : SMul K (PathAlgebra K V) := ⟨fun c a => ⟨c • a.1⟩⟩
  Function.Injective.module K (AddMonoidHom.mk' PathAlgebra.coeff fun _ _ => rfl)
    (fun ⟨_⟩ ⟨_⟩ => congr_arg PathAlgebra.mk) fun _ _ => rfl

/-- `K`-algebra structure on `PathAlgebra K V`. -/
noncomputable instance instAlgebraPathAlgebra (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : Algebra K (PathAlgebra K V) :=
  Algebra.ofModule (fun c x y => congr_arg PathAlgebra.mk (LinearMap.congr_fun (map_smul _ c x.1)
    y.1)) fun c x y => congr_arg PathAlgebra.mk (map_smul (pathMulBilin K V x.1) c y.1)

/-- Enveloping algebra `B = Aᵐᵒᵖ ⊗[K] A` of `A = KQ`. -/
abbrev EnvelopingAlgebra (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V] :
    Type 1 := TensorProduct K (PathAlgebra K V)ᵐᵒᵖ (PathAlgebra K V)

/-- Two-sided multiplication `B →ₐ[K] (End_K A)ᵐᵒᵖ`. -/
noncomputable def regularBimoduleAlgHom (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : EnvelopingAlgebra K V →ₐ[K] (Module.End K (PathAlgebra K V))ᵐᵒᵖ :=
  let e {f g : Module.End K (PathAlgebra K V)} (h : ∀ x, f x = g x) :=
    congr_arg MulOpposite.op (LinearMap.ext h)
  Algebra.TensorProduct.lift
    (AlgHom.ofLinearMap ⟨⟨fun a => .op (LinearMap.mulLeft K a.unop), fun a b => e (add_mul a.unop
      b.unop)⟩, fun c a => e (smul_mul_assoc c a.unop)⟩ (e one_mul) fun a b => e (mul_assoc b.unop
      a.unop))
    (AlgHom.ofLinearMap ⟨⟨fun b => .op (LinearMap.mulRight K b), fun a b => e (mul_add · a b)⟩,
      fun c a => e (mul_smul_comm c · a)⟩ (e mul_one) fun a b => e fun x => (mul_assoc x a b).symm)
    fun a b => e (mul_assoc a.unop · b)

/-- Path algebra `A = KQ` as a right `B`-module. -/
noncomputable def regularBimodule (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ :=
  let f := regularBimoduleAlgHom K V; let u := @MulOpposite.unop (Module.End K (PathAlgebra K V))
  @ModuleCat.of (EnvelopingAlgebra K V)ᵐᵒᵖ _ (PathAlgebra K V) _ (Module.compHom _
    ⟨⟨⟨fun r => u (f r.unop), congr_arg u f.map_one⟩, fun a b => congr_arg u (f.map_mul b.unop
      a.unop)⟩, congr_arg u f.map_zero, fun a b => congr_arg u (f.map_add a.unop b.unop)⟩)

/-- Regular right `B`-module `B_B`. -/
noncomputable def regularRightEnv (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ :=
  ModuleCat.of (EnvelopingAlgebra K V)ᵐᵒᵖ (EnvelopingAlgebra K V)

/-- Left multiplication by `b ∈ B` as an endomorphism of `B_B`. -/
noncomputable def envLeftMulEnd (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (b : EnvelopingAlgebra K V) : regularRightEnv K V ⟶ regularRightEnv K V :=
  ModuleCat.ofHom ⟨⟨(b * ·), mul_add b⟩, fun r x => (mul_assoc b x r.unop).symm⟩

/-- Grade `g_M = inf { i | Ext^i_B(M, B) ≠ 0 }` of `M`. -/
noncomputable def bimoduleGrade (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) : ℕ :=
  open scoped Classical in
  sInf { i : ℕ | Nontrivial (CategoryTheory.Abelian.Ext.{1} M (regularRightEnv K V) i) }

/-- Underlying space of `D Ext^i_B(M, B) = Hom_K(Ext^i_B(M, B), K)`. -/
structure ExtDualSpace (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) (i : ℕ) : Type 1 where
  /-- `K`-linear functional on `Ext^i_B(M, B)`. -/
  func : CategoryTheory.Abelian.Ext.{1} M (regularRightEnv K V) i →ₗ[K] K

/-- Additive group structure on `ExtDualSpace K V M i`. -/
noncomputable instance instAddCommGroupExtDualSpace (K V : Type) [Field K] [Fintype V]
    [DecidableEq V] [Quiver.{1} V] (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) (i : ℕ) :
    AddCommGroup (ExtDualSpace K V M i) :=
  let E := ExtDualSpace K V M i; let _ : Zero E := ⟨⟨0⟩⟩; let _ : Add E := ⟨fun a b => ⟨a.1 + b.1⟩⟩
  let _ : Neg E := ⟨(⟨-·.1⟩)⟩; let _ : Sub E := ⟨fun a b => ⟨a.1 - b.1⟩⟩
  let _ : SMul ℕ E := ⟨fun n a => ⟨n • a.1⟩⟩; let _ : SMul ℤ E := ⟨fun z a => ⟨z • a.1⟩⟩
  Function.Injective.addCommGroup ExtDualSpace.func (fun ⟨_⟩ ⟨_⟩ => congr_arg ExtDualSpace.mk)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Right `B`-module action on `ExtDualSpace K V M i` via left multiplication on `B_B`. -/
noncomputable instance instModuleExtDualSpace (K V : Type) [Field K] [Fintype V] [DecidableEq V]
    [Quiver.{1} V] (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) (i : ℕ) :
    Module (EnvelopingAlgebra K V)ᵐᵒᵖ (ExtDualSpace K V M i) :=
  open CategoryTheory.Abelian in
  let zi := add_zero i; let B := EnvelopingAlgebra K V; let em := envLeftMulEnd K V
  let he {g h : regularRightEnv K V ⟶ regularRightEnv K V} (p : ∀ c : B, g.hom c = h.hom c)
      (α : Ext.{1} M (regularRightEnv K V) i) :=
    congr_arg (fun k => α.comp (Ext.mk₀ k) zi) (ModuleCat.hom_ext (LinearMap.ext p))
  let mk {f g : Ext.{1} M (regularRightEnv K V) i →ₗ[K] K} (h : ∀ α, f α = g α) :
      ExtDualSpace.mk f = ⟨g⟩ := congr_arg ExtDualSpace.mk (LinearMap.ext h)
  { smul r φ := ⟨φ.1.comp ((Ext.mk₀ (em r.unop)).postcompOfLinear K M zi)⟩
    one_smul := fun ⟨f⟩ => mk fun α => congr_arg f ((he one_mul α).trans α.comp_mk₀_id)
    mul_smul r s := fun ⟨f⟩ => mk fun α => congr_arg f ((he (mul_assoc s.unop r.unop) α).trans
      ((congr_arg (α.comp · zi) (Ext.mk₀_comp_mk₀ (em r.unop) (em s.unop)).symm).trans
        (Ext.comp_assoc α (Ext.mk₀ (em r.unop)) (Ext.mk₀ (em s.unop)) zi (zero_add 0) zi).symm))
    smul_zero _ := rfl, smul_add _ _ _ := rfl
    add_smul r s := fun ⟨f⟩ => mk fun α => (congr_arg f ((he (add_mul r.unop s.unop) α).trans
      ((congr_arg (α.comp · zi) (Ext.mk₀_add (em r.unop) (em s.unop))).trans
        (α.comp_add _ _ zi)))).trans (map_add f ..)
    zero_smul := fun ⟨f⟩ => mk fun α => (congr_arg f ((he zero_mul α).trans ((congr_arg
      (α.comp · zi) (Ext.mk₀_zero _ _)).trans (α.comp_zero _ _ _ zi)))).trans (map_zero f) }

/-- `K`-dual `D Ext^i_B(M, B)` as a right `B`-module. -/
noncomputable def extDualModule (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) (i : ℕ) :
    ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ :=
  ModuleCat.of (EnvelopingAlgebra K V)ᵐᵒᵖ (ExtDualSpace K V M i)

/-- Grade-dual operator `W(M) = D Ext^{g_M}_B(M, B)`. -/
noncomputable def gradeDual (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (M : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ) : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ :=
  extDualModule K V M (bimoduleGrade K V M)

/-- `t`-th iterate `W^t(A)` with `W^0(A) = A`. -/
noncomputable def iterGradeDual (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{1} V]
    (t : ℕ) : ModuleCat.{1} (EnvelopingAlgebra K V)ᵐᵒᵖ := (gradeDual K V)^[t] (regularBimodule K V)

/-- Adjacency of the Dynkin diagram `A_n` on `Fin n`. -/
def dynkinAdjA (n : ℕ) (i j : Fin n) : Prop := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

/-- Adjacency of the Dynkin diagram `D_n` on `Fin n` (branch `2`, leaves `0, 1`). -/
def dynkinAdjD (n : ℕ) (i j : Fin n) : Prop :=
  (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
    (2 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (2 ≤ j.1 ∧ j.1 + 1 = i.1)

/-- Adjacency of the Dynkin diagram `E_n` on `Fin n` (Bourbaki numbering). -/
def dynkinAdjE (n : ℕ) (i j : Fin n) : Prop :=
  (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) ∨
    (2 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (2 ≤ j.1 ∧ j.1 + 1 = i.1)

/-- Orientation of a simple graph `(W, adj)` as a quiver on `V`. -/
def IsQuiverOrientationOf (V : Type) [Quiver.{1} V] {W : Type} (adj : W → W → Prop) : Prop :=
  ∃ e : V ≃ W, (∀ u v : V, Subsingleton (u ⟶ v)) ∧
    (∀ u v : V, Nonempty (u ⟶ v) → ¬Nonempty (v ⟶ u)) ∧
    (∀ u v : V, (Nonempty (u ⟶ v) ∨ Nonempty (v ⟶ u)) ↔ adj (e u) (e v))

/-- Finite connected Dynkin quiver (`A_n`, `D_n`, `E_6`, `E_7`, `E_8`). -/
def IsDynkinQuiver (V : Type) [Quiver.{1} V] : Prop :=
  (∃ n : ℕ, 1 ≤ n ∧ IsQuiverOrientationOf V (dynkinAdjA n)) ∨
    (∃ n : ℕ, 4 ≤ n ∧ IsQuiverOrientationOf V (dynkinAdjD n)) ∨
    IsQuiverOrientationOf V (dynkinAdjE 6) ∨ IsQuiverOrientationOf V (dynkinAdjE 7) ∨
    IsQuiverOrientationOf V (dynkinAdjE 8)

/-- Eventual periodicity of iterated grade-duals `W^t(KQ)` for finite connected Dynkin quivers. -/
theorem main :
    ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [Quiver.{1} V],
      IsDynkinQuiver V →
      ∃ l m : ℕ, 1 ≤ m ∧ Nonempty (iterGradeDual K V l ≅ iterGradeDual K V (l + m)) := by
  sorry

end OMA.S_mo_372270
