import OMAStatements.S_mo_486103
namespace OMA.S_mo_486103

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u

section Comparison

variable {A : Type u} [Ring A]

private theorem q0 {Y X : ModuleCat.{u} A} (S : Short Y X) :
    S.i ≫ S.p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact S.exactness.apply_apply_eq_zero x

private theorem q1 {Y X W : ModuleCat.{u} A} (S : Short Y X)
    (b : S.mid ⟶ W) (hb : S.i ≫ b = 0) :
    ∃ c : X ⟶ W, S.p ≫ c = b := by
  have he : Function.Exact S.i.hom S.p.hom := S.exactness
  let e := he.linearEquivOfSurjective S.surj
  have hk : S.i.hom.range ≤ b.hom.ker := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hb) x
  let c := ModuleCat.ofHom ((S.i.hom.range.liftQ b.hom hk).comp e.symm.toLinearMap)
  refine ⟨c, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change (S.i.hom.range.liftQ b.hom hk) (e.symm (S.p.hom x)) = b.hom x
  rw [Function.Exact.linearEquivOfSurjective_symm_apply]
  rfl

private theorem q2 {Y X W : ModuleCat.{u} A} (S : Short Y X)
    (hW : Injective W) (b : Y ⟶ W) :
    ∃ c : S.mid ⟶ W, S.i ≫ c = b := by
  let : Injective W := hW
  let : Mono S.i := (ModuleCat.mono_iff_injective _).2 S.inj
  exact ⟨Injective.factorThru b S.i, Injective.comp_factorThru b S.i⟩

private theorem q3 {Y X Y' X' : ModuleCat.{u} A} (S : Short Y X)
    (T : Short Y' X') (hT : Injective T.mid) (f : Y ⟶ Y') :
    ∃ g : X ⟶ X', ShortDiagram f g S T := by
  obtain ⟨b, hb⟩ := q2 S hT (f ≫ T.i)
  obtain ⟨g, hg⟩ := q1 S (b ≫ T.p) (by
    rw [← Category.assoc, hb, Category.assoc, q0, comp_zero])
  exact ⟨g, b, hb, hg.symm⟩

private theorem q4 {Y X Y' X' : ModuleCat.{u} A} {S : Short Y X}
    {T : Short Y' X'} {f f' : Y ⟶ Y'} {g g' : X ⟶ X'}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' S T)
    (r : S.mid ⟶ T.mid) (hr : S.i ≫ r = (f - f') ≫ T.i)
    (hr' : r ≫ T.p = 0) :
    ∃ b : X ⟶ T.mid, g - g' = b ≫ T.p := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  obtain ⟨s, hs⟩ := q1 S (b - b' - r) (by
    rw [Preadditive.comp_sub, Preadditive.comp_sub, h₁, h₁', hr, Preadditive.sub_comp, sub_self])
  let : Epi S.p := (ModuleCat.epi_iff_surjective _).2 S.surj
  refine ⟨s, (cancel_epi S.p).mp ?_⟩
  rw [← Category.assoc, hs, Preadditive.sub_comp, Preadditive.sub_comp, h₂, h₂', hr', sub_zero,
    Preadditive.comp_sub]

private theorem q5 {Y X : ModuleCat.{u} A} (S : Short Y X) :
    ShortDiagram (𝟙 Y) (𝟙 X) S S :=
  ⟨𝟙 _, by simp, by simp⟩

private theorem q6 {Y X Y' X' Y'' X'' : ModuleCat.{u} A}
    {S : Short Y X} {T : Short Y' X'} {U : Short Y'' X''}
    {f : Y ⟶ Y'} {g : X ⟶ X'} {f' : Y' ⟶ Y''} {g' : X' ⟶ X''}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' T U) :
    ShortDiagram (f ≫ f') (g ≫ g') S U := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  exact ⟨b ≫ b', by rw [← Category.assoc, h₁, Category.assoc, h₁', Category.assoc],
    by rw [Category.assoc, h₂', ← Category.assoc, h₂, Category.assoc]⟩

private theorem q7 {Y : ModuleCat.{u} A} :
    ∀ (k : ℕ) {X : ModuleCat.{u} A} (S : Extension Y k X), Diagram (𝟙 Y) k (𝟙 X) S S
  | 0, _, S => q5 S
  | k + 1, _, S => ⟨𝟙 _, q7 k S.2.1, q5 S.2.2⟩

private theorem q8 {Y Y' Y'' : ModuleCat.{u} A}
    (f : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    ∀ (k : ℕ) {X X' X'' : ModuleCat.{u} A} {g : X ⟶ X'} {g' : X' ⟶ X''}
      {S : Extension Y k X} {T : Extension Y' k X'} {U : Extension Y'' k X''},
      Diagram f k g S T → Diagram f' k g' T U → Diagram (f ≫ f') k (g ≫ g') S U
  | 0, _, _, _, _, _, _, _, _, h, h' => q6 h h'
  | k + 1, _, _, _, _, _, _, _, _, ⟨b, h, h₀⟩, ⟨b', h', h₀'⟩ =>
    ⟨b ≫ b', q8 f f' k h h', q6 h₀ h₀'⟩

private abbrev q9 {Y X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k X → Σ Z : ModuleCat.{u} A, Short Z X
  | 0, S => ⟨Y, S⟩
  | _ + 1, S => ⟨S.1, S.2.2⟩

private def qa {Y : ModuleCat.{u} A} :
    (k : ℕ) → {X : ModuleCat.{u} A} → Extension Y k X → Prop
  | 0, _, S => Injective (show Short Y _ from S).mid
  | k + 1, _, S => qa k S.2.1 ∧ Injective S.2.2.mid

private theorem qb {Y X : ModuleCat.{u} A} (k : ℕ) (S : Extension Y k X)
    (h : qa k S) : Injective (q9 k S).2.mid := by
  cases k with
  | zero => exact h
  | succ k => exact h.2

private theorem qc {Y Y' : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {X X' : ModuleCat.{u} A} (S : Extension Y k X) (T : Extension Y' k X'),
      qa k T → ∃ g : X ⟶ X', Diagram f k g S T
  | 0, _, _, S, T, hT => q3 S T hT f
  | k + 1, _, _, S, T, hT => by
    obtain ⟨b, hb⟩ := qc f k S.2.1 T.2.1 hT.1
    obtain ⟨g, hg⟩ := q3 S.2.2 T.2.2 hT.2 b
    exact ⟨g, b, hb, hg⟩

private theorem qd {Y Y' : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {X X' : ModuleCat.{u} A} {S : Extension Y k X} {T : Extension Y' k X'},
      qa k T → ∀ {g g' : X ⟶ X'}, Diagram f k g S T → Diagram f k g' S T →
      ∃ b : X ⟶ (q9 k T).2.mid, g - g' = b ≫ (q9 k T).2.p
  | 0, _, _, _, _, _, _, _, h, h' =>
    q4 h h' 0 (by rw [sub_self, zero_comp, comp_zero]) (by simp)
  | k + 1, _, _, S, T, hT, _, _, ⟨c, hc, hc₀⟩, ⟨c', hc', hc₀'⟩ => by
    obtain ⟨b, hb⟩ := qd f k hT.1 hc hc'
    obtain ⟨r, hr⟩ := q2 S.2.2 (qb k T.2.1 hT.1) b
    exact q4 (S := S.2.2) (T := T.2.2) hc₀ hc₀' (r ≫ (q9 k T.2.1).2.p ≫ T.2.2.i)
      (by rw [← Category.assoc, hr, ← Category.assoc, ← hb])
      (by simp [q0])

private def qe {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    Submodule A (T.mid × X) :=
  (T.p.hom.comp (LinearMap.fst A T.mid X) - g.hom.comp (LinearMap.snd A T.mid X)).ker

private theorem qf {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K)
    (z : T.mid × X) : z ∈ qe T g ↔ T.p z.1 = g z.2 :=
  sub_eq_zero

private def qg {Y K X W : ModuleCat.{u} A} {T : Short Y K} {g : X ⟶ K}
    (b : W ⟶ T.mid) (c : W ⟶ X) (hc : b ≫ T.p = c ≫ g) :
    W ⟶ ModuleCat.of A (qe T g) :=
  ModuleCat.ofHom ((b.hom.prod c.hom).codRestrict _ fun x =>
    (qf T g _).2 (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hc) x))

private def qh {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) : Short Y X where
  mid := ModuleCat.of A (qe T g)
  i := qg T.i 0 (by rw [q0, zero_comp])
  p := ModuleCat.ofHom ((LinearMap.snd A T.mid X).comp (qe T g).subtype)
  inj := by
    intro x y h
    exact T.inj (congrArg (fun z : qe T g => z.val.1) h)
  surj := by
    intro x
    obtain ⟨b, hb⟩ := T.surj (g x)
    exact ⟨⟨(b, x), (qf T g _).2 hb⟩, rfl⟩
  exactness := by
    rintro ⟨⟨b, x⟩, hx⟩
    change x = 0 ↔ ∃ y : Y, _
    constructor
    · rintro rfl
      obtain ⟨y, hy⟩ := (T.exactness b).mp
        ((qf T g _).1 hx |>.trans (map_zero g.hom))
      exact ⟨y, Subtype.ext (Prod.ext hy rfl)⟩
    · rintro ⟨y, hy⟩
      exact (congrArg (fun z : qe T g => z.val.2) hy).symm

private def qi {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    (qh T g).mid ⟶ T.mid :=
  ModuleCat.ofHom ((LinearMap.fst A T.mid X).comp (qe T g).subtype)

private theorem qj {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    ShortDiagram (𝟙 Y) g (qh T g) T := by
  refine ⟨qi T g, ?_, ?_⟩
  · rw [Category.id_comp]
    rfl
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (qf T g _).1 x.property)

private theorem qk {Y Y' K X : ModuleCat.{u} A} {S : Short Y X} {T : Short Y' K}
    {f : Y ⟶ Y'} {g : X ⟶ K} (h : ShortDiagram f g S T) :
    ShortDiagram f (𝟙 X) S (qh T g) := by
  obtain ⟨b, hb, hp⟩ := h
  refine ⟨qg b S.p hp, ?_, by simp only [Category.comp_id]; rfl⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hb) x) ?_
  exact S.exactness.apply_apply_eq_zero x

private theorem ql {Y K X : ModuleCat.{u} A} (T : Short Y K) {g g' : X ⟶ K}
    (b : X ⟶ T.mid) (hb : g - g' = b ≫ T.p) :
    ShortDiagram (𝟙 Y) (𝟙 X) (qh T g) (qh T g') := by
  let S := qh T g
  obtain ⟨c, hc, hp⟩ := qj T g
  apply qk
  refine ⟨c - S.p ≫ b, ?_, ?_⟩
  · rw [Preadditive.comp_sub, hc, ← Category.assoc, q0, zero_comp, sub_zero]
  · rw [Preadditive.sub_comp, hp, Category.assoc, ← hb, ← Preadditive.comp_sub]
    simp

private def qm {Y K X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k K → (X ⟶ K) → Extension Y k X
  | 0, T, g => qh T g
  | _ + 1, T, g => ⟨T.1, T.2.1, qh T.2.2 g⟩

private theorem qn {Y K X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (T : Extension Y k K) (g : X ⟶ K),
      Diagram (𝟙 Y) k g (qm k T g) T
  | 0, T, g => qj T g
  | k + 1, T, g => ⟨𝟙 _, q7 k T.2.1, qj T.2.2 g⟩

private theorem qo {Y Y' K X : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {S : Extension Y k X} {T : Extension Y' k K} {g : X ⟶ K},
      Diagram f k g S T → Diagram f k (𝟙 X) S (qm k T g)
  | 0, _, _, _, h => qk h
  | _ + 1, _, _, _, ⟨b, hb, h⟩ => ⟨b, hb, qk h⟩

private theorem qp {Y K X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (T : Extension Y k K) {g g' : X ⟶ K}
      (b : X ⟶ (q9 k T).2.mid), g - g' = b ≫ (q9 k T).2.p →
      Diagram (𝟙 Y) k (𝟙 X) (qm k T g) (qm k T g')
  | 0, T, _, _, b, hb => ql T b hb
  | k + 1, T, _, _, b, hb => ⟨𝟙 _, q7 k T.2.1, ql T.2.2 b hb⟩

private def qq {Y K X : ModuleCat.{u} A} (k : ℕ) (T : Extension Y k K)
    (g g' : X ⟶ K) : Prop :=
  ∃ b : X ⟶ (q9 k T).2.mid, g - g' = b ≫ (q9 k T).2.p

private noncomputable def qr {Y K X : ModuleCat.{u} A} (k : ℕ)
    (T : Extension Y k K) (hT : qa k T) :
    YonedaExt Y X k ≃ Quot (qq (X := X) k T) := by
  let g (S : Extension Y k X) := (qc (𝟙 Y) k S T hT).choose
  have hg (S : Extension Y k X) : Diagram (𝟙 Y) k (g S) S T :=
    (qc (𝟙 Y) k S T hT).choose_spec
  refine
    { toFun := Quot.lift (fun S => Quot.mk _ (g S)) ?_
      invFun := Quot.lift (fun f => Quot.mk _ (qm k T f)) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro S S' h
    have hh : Diagram (𝟙 Y) k (g S') S T := by
      simpa only [Category.id_comp] using q8 (𝟙 Y) (𝟙 Y) k h (hg S')
    exact Quot.sound (qd (𝟙 Y) k hT (hg S) hh)
  · intro f f' h
    obtain ⟨b, hb⟩ := h
    exact Quot.sound (qp k T b hb)
  · intro q
    refine Quot.inductionOn q fun S => ?_
    exact (Quot.sound (qo (𝟙 Y) k (hg S))).symm
  · intro q
    refine Quot.inductionOn q fun f => ?_
    exact Quot.sound (qd (𝟙 Y) k hT (hg _) (qn k T f))

end Comparison

section Cohomology

variable (F : Type u) [Field F] {A : Type u} [Ring A] [Algebra F A]

private theorem qs {B : Type u} [Ring B] {W X Y : ModuleCat.{u} B}
    {f : W ⟶ X} {g : X ⟶ Y} (h : f ≫ g = 0) (x : W) :
    g (f x) = 0 :=
  DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

private theorem qt {W X : ModuleCat.{u} A}
    (f : W ⟶ (coinduction F).obj X) (h : ∀ w : W, evaluate F X (f w) = 0) :
    f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro a
  have h' := h ((show A from a) • w)
  let e := ModuleCat.CoextendScalars.equiv (algebraMap F A)
    ((ModuleCat.restrictScalars (algebraMap F A)).obj X)
  change e (f.hom ((show A from a) • w)) (1 : A) = 0 at h'
  rw [map_smul f.hom] at h'
  change e (f.hom w) ((1 : A) * (show A from a)) = 0 at h'
  change e (f.hom w) a = 0
  exact (congrArg (fun b : A => e (f.hom w) b) (one_mul (show A from a))).symm.trans h'

private noncomputable def ev (N : ModuleCat.{u} A) (k : ℕ) (x : J F N (k + 1)) :
    J F N k :=
  evaluate F (J F N k) x

private theorem qu (N : ModuleCat.{u} A) (k : ℕ) :
    ev F N k 0 = 0 :=
  map_zero (evaluate F (J F N k)).hom

private theorem qv (N : ModuleCat.{u} A) (x : N) :
    ev F N 0 (d F N 0 x) = x := by
  change (1 : A) • x = x
  simp

private theorem qw (N : ModuleCat.{u} A) (k : ℕ) (x : J F N (k + 1)) :
    ev F N (k + 1) (d F N (k + 1) x) =
      d F N k (ev F N k x) + ((-1 : ℤ) ^ (k + 1)) • x := by
  let R := ModuleCat.restrictScalars (algebraMap F A)
  let m : R.obj (J F N (k + 1)) ⟶ R.obj (J F N (k + 1)) :=
    evaluate F (J F N k) ≫ R.map (d F N k) +
      ((-1 : ℤ) ^ (k + 1)) • 𝟙 (R.obj (J F N (k + 1)))
  change m ((1 : A) • x) = m x
  rw [one_smul]

private theorem d_sq (N : ModuleCat.{u} A) : ∀ k, d F N k ≫ d F N (k + 1) = 0
  | 0 => by
    apply qt F (X := J F N 1)
    intro x
    change ev F N 1 (d F N 1 (d F N 0 x)) = 0
    rw [qw, qv]
    simp
  | k + 1 => by
    apply qt F (X := J F N ((k + 1) + 1))
    intro x
    change ev F N (k + 2) (d F N (k + 2) (d F N (k + 1) x)) = 0
    rw [qw, qw]
    rw [map_add (d F N (k + 1)).hom, map_zsmul (d F N (k + 1)).hom,
      qs (d_sq N k), zero_add]
    have hsign : (-1 : ℤ) ^ (k + 1 + 1) = -((-1 : ℤ) ^ (k + 1)) := by
      rw [pow_succ, mul_neg_one]
    rw [hsign, neg_zsmul]
    exact add_neg_cancel _

private theorem qx (N : ModuleCat.{u} A) (k : ℕ) :
    Function.Exact (d F N k) (d F N (k + 1)) := by
  intro x
  constructor
  · intro hx
    let s := (-1 : ℤ) ^ (k + 1)
    have hs : s * s = 1 := by
      dsimp [s]
      rw [← mul_pow]
      simp
    have hz := qw F N k x
    rw [hx, qu] at hz
    have he : d F N k (ev F N k x) = -(s • x) :=
      eq_neg_of_add_eq_zero_left hz.symm
    refine ⟨(-s) • ev F N k x, ?_⟩
    rw [map_zsmul (d F N k).hom, he, zsmul_neg, neg_zsmul, neg_neg, ← mul_zsmul, hs, one_zsmul]
  · rintro ⟨y, rfl⟩
    exact qs (d_sq F N k) y

private theorem qy (N : ModuleCat.{u} A) : Function.Injective (d F N 0) := by
  intro x y h
  have h' := congrArg (ev F N 0) h
  rw [qv, qv] at h'
  exact h'

private theorem qz (X : ModuleCat.{u} A) :
    Injective ((coinduction F).obj X) := by
  let R := ModuleCat.restrictScalars (algebraMap F A)
  have : Injective (R.obj X) := by
    constructor
    intro L M g i hi
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective i).1 hi))
    refine ⟨ModuleCat.ofHom (X := M) (Y := R.obj X) (g.hom.comp r), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    change g.hom (r (i.hom x)) = g.hom x
    exact congrArg g.hom (DFunLike.congr_fun hr x)
  exact Injective.injective_of_adjoint (ModuleCat.restrictCoextendScalarsAdj (algebraMap F A)) _

private noncomputable abbrev K (N : ModuleCat.{u} A) : ℕ → ModuleCat.{u} A
  | 0 => N
  | k + 1 => ModuleCat.of A ((d F N (k + 2)).hom.ker)

private noncomputable def incl (N : ModuleCat.{u} A) :
    (k : ℕ) → K F N k ⟶ J F N (k + 1)
  | 0 => d F N 0
  | k + 1 => ModuleCat.ofHom (X := K F N (k + 1)) (Y := J F N (k + 2))
      (d F N (k + 2)).hom.ker.subtype

private theorem qA (N : ModuleCat.{u} A) :
    ∀ k, Function.Injective (incl F N k)
  | 0 => qy F N
  | _ + 1 => Subtype.val_injective

private theorem qB (N : ModuleCat.{u} A) :
    ∀ k, incl F N k ≫ d F N (k + 1) = 0
  | 0 => d_sq F N 0
  | _ + 1 => ModuleCat.hom_ext (LinearMap.ext fun x => x.property)

private noncomputable def onto (N : ModuleCat.{u} A) (k : ℕ) :
    J F N (k + 1) ⟶ K F N (k + 1) :=
  ModuleCat.ofHom (X := J F N (k + 1)) (Y := K F N (k + 1))
    ((d F N (k + 1)).hom.codRestrict _ fun x => qs (d_sq F N (k + 1)) x)

private theorem qC (N : ModuleCat.{u} A) (k : ℕ) :
    onto F N k ≫ incl F N (k + 1) = d F N (k + 1) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private noncomputable def qD (N : ModuleCat.{u} A) (k : ℕ) :
    Short (K F N k) (K F N (k + 1)) where
  mid := J F N (k + 1)
  i := incl F N k
  p := onto F N k
  inj := qA F N k
  surj := by
    intro y
    obtain ⟨x, hx⟩ := (qx F N (k + 1) y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  exactness := by
    intro x
    constructor
    · intro hx
      have he : d F N (k + 1) x = 0 := congrArg Subtype.val hx
      cases k with
      | zero => exact (qx F N 0 x).mp he
      | succ k => exact ⟨⟨x, he⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (qs (qB F N k) y)

private noncomputable def tower (N : ModuleCat.{u} A) :
    (k : ℕ) → Extension N k (K F N (k + 1))
  | 0 => qD F N 0
  | k + 1 => ⟨K F N (k + 1), tower N k, qD F N (k + 1)⟩

private theorem qE (N : ModuleCat.{u} A) : ∀ k, qa k (tower F N k)
  | 0 => qz F N
  | k + 1 => ⟨qE N k, qz F (J F N (k + 1))⟩

private theorem qF (N X : ModuleCat.{u} A) (k : ℕ) (g g' : X ⟶ K F N (k + 1)) :
    qq k (tower F N k) g g' ↔
      ∃ b : X ⟶ J F N (k + 1), g - g' = b ≫ onto F N k := by
  cases k <;> rfl

private noncomputable def qG (N X : ModuleCat.{u} A) (k : ℕ) :
    (X ⟶ K F N (k + 1)) ≃ Cocycles F X N (k + 1) where
  toFun g := ⟨g ≫ incl F N (k + 1), by
    change (g ≫ incl F N (k + 1)) ≫ d F N (k + 2) = 0
    rw [Category.assoc, qB, comp_zero]⟩
  invFun f := ModuleCat.ofHom (X := X) (Y := K F N (k + 1)) (f.val.hom.codRestrict _ fun x =>
    qs (show f.val ≫ d F N (k + 2) = 0 from f.property) x)
  left_inv _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)
  right_inv _ := Subtype.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem qH (N X : ModuleCat.{u} A) (k : ℕ) (g g' : X ⟶ K F N (k + 1)) :
    qq k (tower F N k) g g' ↔
      (Boundaries F X N k).quotientRel (qG F N X k g) (qG F N X k g') := by
  rw [qF, Submodule.quotientRel_def]
  change (∃ b : X ⟶ J F N (k + 1), g - g' = b ≫ onto F N k) ↔
    ∃ b : X ⟶ J F N (k + 1),
      b ≫ d F N (k + 1) = (g ≫ incl F N (k + 1)) - (g' ≫ incl F N (k + 1))
  let : Mono (incl F N (k + 1)) := (ModuleCat.mono_iff_injective _).2 (qA F N (k + 1))
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, Eq.symm ?_⟩
    rw [← Preadditive.sub_comp, hb, Category.assoc, qC]
  · rintro ⟨b, hb⟩
    refine ⟨b, (cancel_mono (incl F N (k + 1))).mp ?_⟩
    rw [Preadditive.sub_comp, Category.assoc, qC]
    exact hb.symm

private noncomputable def qI (N X : ModuleCat.{u} A) (k : ℕ) :
    Quot (qq (X := X) k (tower F N k)) ≃ Hochschild F X N k :=
  Quot.congr (qG F N X k) (qH F N X k)

end Cohomology

section LinearComparison

variable {A : Type u} [Ring A]

private theorem qJ {Y X Y' X' : ModuleCat.{u} A}
    {f f' : Y ⟶ Y'} {g g' : X ⟶ X'} {S : Short Y X} {T : Short Y' X'}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' S T) :
    ShortDiagram (f + f') (g + g') S T := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  exact ⟨b + b', by rw [Preadditive.comp_add, Preadditive.add_comp, h₁, h₁'],
    by rw [Preadditive.add_comp, Preadditive.comp_add, h₂, h₂']⟩

private theorem qK {Y X Y' X' : ModuleCat.{u} A} :
    ∀ (k : ℕ) {f f' : Y ⟶ Y'} {g g' : X ⟶ X'}
      {S : Extension Y k X} {T : Extension Y' k X'},
      Diagram f k g S T → Diagram f' k g' S T → Diagram (f + f') k (g + g') S T
  | 0, _, _, _, _, _, _, h, h' => qJ h h'
  | k + 1, _, _, _, _, _, _, ⟨b, h, h₀⟩, ⟨b', h', h₀'⟩ =>
    ⟨b + b', qK k h h', qJ h₀ h₀'⟩

private def qL {Y X : ModuleCat.{u} A} (S : Short Y X) : Short (double Y) (double X) where
  mid := double S.mid
  i := ModuleCat.ofHom (S.i.hom.prodMap S.i.hom)
  p := ModuleCat.ofHom (S.p.hom.prodMap S.p.hom)
  inj := by
    intro x y h
    exact Prod.ext (S.inj (congrArg Prod.fst h)) (S.inj (congrArg Prod.snd h))
  surj := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := S.surj x
    obtain ⟨b, hb⟩ := S.surj y
    exact ⟨(a, b), Prod.ext ha hb⟩
  exactness := by
    intro z
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (S.exactness z.1).1 (congrArg Prod.fst h)
      obtain ⟨b, hb⟩ := (S.exactness z.2).1 (congrArg Prod.snd h)
      exact ⟨(a, b), Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact Prod.ext (S.exactness.apply_apply_eq_zero a) (S.exactness.apply_apply_eq_zero b)

private def qM {Y X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k X → Extension (double Y) k (double X)
  | 0, S => qL S
  | k + 1, S => ⟨double S.1, qM k S.2.1, qL S.2.2⟩

private theorem qN {Y X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (S : Extension Y k X),
      Diagram (first Y) k (first X) (qM k S) S
  | 0, S => ⟨first (show Short Y X from S).mid, rfl, rfl⟩
  | k + 1, S => ⟨first S.1, qN k S.2.1, first S.2.2.mid, rfl, rfl⟩

private theorem qO {Y X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (S : Extension Y k X),
      Diagram (second Y) k (second X) (qM k S) S
  | 0, S => ⟨second (show Short Y X from S).mid, rfl, rfl⟩
  | k + 1, S => ⟨second S.1, qO k S.2.1, second S.2.2.mid, rfl, rfl⟩

private def qP {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) : X ⟶ double Y :=
  ModuleCat.ofHom (f.hom.prod g.hom)

private theorem qQ {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) :
    qP f g ≫ first Y = f :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem qR {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) :
    qP f g ≫ second Y = g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem qS {Y K X : ModuleCat.{u} A} (k : ℕ)
    (S : Extension Y k X) (T : Extension Y k K) (hT : qa k T)
    (g : X ⟶ K) (h : Diagram (𝟙 Y) k g S T) :
    qr k T hT (Quot.mk _ S) = Quot.mk _ g :=
  Quot.sound (qd (𝟙 Y) k hT
    (qc (𝟙 Y) k S T hT).choose_spec h)

variable (F : Type u) [Field F] [Algebra F A]

private theorem qT {Y X Y' X' : ModuleCat.{u} A} (c : F)
    {f : Y ⟶ Y'} {g : X ⟶ X'} {S : Short Y X} {T : Short Y' X'}
    (h : ShortDiagram f g S T) : ShortDiagram (c • f) (c • g) S T := by
  obtain ⟨b, h₁, h₂⟩ := h
  exact ⟨c • b, by rw [Linear.comp_smul, Linear.smul_comp, h₁],
    by rw [Linear.smul_comp, Linear.comp_smul, h₂]⟩

private theorem qU {Y X Y' X' : ModuleCat.{u} A} (c : F) :
    ∀ (k : ℕ) {f : Y ⟶ Y'} {g : X ⟶ X'} {S : Extension Y k X} {T : Extension Y' k X'},
      Diagram f k g S T → Diagram (c • f) k (c • g) S T
  | 0, _, _, _, _, h => qT F c h
  | k + 1, _, _, _, _, ⟨b, h, h₀⟩ =>
    ⟨c • b, qU c k h, qT F c h₀⟩

private noncomputable def qV (N X : ModuleCat.{u} A) (k : ℕ) :
    YonedaExt N X k ≃ Hochschild F X N k :=
  (qr k (tower F N k) (qE F N k)).trans (qI F N X k)

private noncomputable def qW {N X : ModuleCat.{u} A} {k : ℕ}
    (g : X ⟶ K F N (k + 1)) : Hochschild F X N k :=
  Submodule.Quotient.mk (qG F N X k g)

private theorem qX {N X : ModuleCat.{u} A} {k : ℕ}
    (g g' : X ⟶ K F N (k + 1)) :
    qW F (g + g') = qW F g + qW F g' := by
  change Submodule.Quotient.mk (qG F N X k (g + g')) =
    Submodule.Quotient.mk (qG F N X k g) + Submodule.Quotient.mk (qG F N X k g')
  rw [← Submodule.Quotient.mk_add]
  rfl

private theorem qY {N X : ModuleCat.{u} A} {k : ℕ}
    (c : F) (g : X ⟶ K F N (k + 1)) :
    qW F (c • g) = c • qW F g := by
  change Submodule.Quotient.mk (qG F N X k (c • g)) =
    c • Submodule.Quotient.mk (qG F N X k g)
  rw [← Submodule.Quotient.mk_smul]
  rfl

private theorem qZ {N X : ModuleCat.{u} A} {k : ℕ} (S : Extension N k X)
    (g : X ⟶ K F N (k + 1)) (h : Diagram (𝟙 N) k g S (tower F N k)) :
    qV F N X k (Quot.mk _ S) = qW F g := by
  change qI F N X k (qr k (tower F N k) (qE F N k)
    (Quot.mk _ S)) = _
  rw [qS k S (tower F N k) (qE F N k) g h]
  rfl

private theorem z0 {N Y X : ModuleCat.{u} A} {k : ℕ} {f : Y ⟶ N}
    {S : Extension Y k X} {g g' : X ⟶ K F N (k + 1)}
    (h : Diagram f k g S (tower F N k)) (h' : Diagram f k g' S (tower F N k)) :
    qW F g = qW F g' :=
  Quotient.sound ((qH F N X k g g').1 (qd f k (qE F N k) h h'))

private theorem z1 {N X : ModuleCat.{u} A} {k : ℕ} (x : YonedaExt N X k) :
    ∃ g : X ⟶ K F N (k + 1), qV F N X k x = qW F g := by
  refine Quot.inductionOn x fun S => ?_
  obtain ⟨g, h⟩ := qc (𝟙 N) k S (tower F N k) (qE F N k)
  exact ⟨g, qZ F S g h⟩

private theorem z2 {N X : ModuleCat.{u} A} {k : ℕ} (x y z : YonedaExt N X k) :
    BaerSum x y z ↔ qV F N X k z = qV F N X k x + qV F N X k y := by
  let T := tower F N k
  have hT := qE F N k
  constructor
  · rintro ⟨V, S₁, S₂, S₃, rfl, rfl, rfl, h₁, h₂, h₃⟩
    obtain ⟨g₁, c₁⟩ := qc (𝟙 N) k S₁ T hT
    obtain ⟨g₂, c₂⟩ := qc (𝟙 N) k S₂ T hT
    obtain ⟨g₃, c₃⟩ := qc (𝟙 N) k S₃ T hT
    have a₁ : Diagram (first N) k g₁ V T := by
      simpa only [Category.comp_id, Category.id_comp] using q8 _ _ k h₁ c₁
    have a₂ : Diagram (second N) k g₂ V T := by
      simpa only [Category.comp_id, Category.id_comp] using q8 _ _ k h₂ c₂
    have a₃ : Diagram (first N + second N) k g₃ V T := by
      simpa only [Category.comp_id, Category.id_comp] using q8 _ _ k h₃ c₃
    rw [qZ F S₁ g₁ c₁, qZ F S₂ g₂ c₂,
      qZ F S₃ g₃ c₃, ← qX]
    exact z0 F a₃ (qK k a₁ a₂)
  · intro h
    obtain ⟨g₁, h₁⟩ := z1 F x
    obtain ⟨g₂, h₂⟩ := z1 F y
    let V := qm k (qM k T) (qP g₁ g₂)
    let U₁ := qm k T g₁
    let U₂ := qm k T g₂
    let U₃ := qm k T (g₁ + g₂)
    have dV : Diagram (𝟙 (double N)) k (qP g₁ g₂) V (qM k T) :=
      qn k (qM k T) _
    have a₁ : Diagram (first N) k g₁ V T := by
      simpa only [Category.id_comp, qQ] using q8 _ _ k dV (qN k T)
    have a₂ : Diagram (second N) k g₂ V T := by
      simpa only [Category.id_comp, qR] using q8 _ _ k dV (qO k T)
    refine ⟨V, U₁, U₂, U₃, (qV F N X k).injective ?_,
      (qV F N X k).injective ?_, (qV F N X k).injective ?_,
      qo _ k a₁, qo _ k a₂, qo _ k (qK k a₁ a₂)⟩
    · exact (qZ F U₁ g₁ (qn k T g₁)).trans h₁.symm
    · exact (qZ F U₂ g₂ (qn k T g₂)).trans h₂.symm
    · rw [qZ F U₃ (g₁ + g₂) (qn k T _), qX, h, h₁, h₂]

private theorem z3 {N X : ModuleCat.{u} A} {k : ℕ} (c : F) (x y : YonedaExt N X k) :
    YonedaSMul F c x y ↔ qV F N X k y = c • qV F N X k x := by
  let T := tower F N k
  have hT := qE F N k
  constructor
  · rintro ⟨S₁, S₂, rfl, rfl, h⟩
    obtain ⟨g₁, c₁⟩ := qc (𝟙 N) k S₁ T hT
    obtain ⟨g₂, c₂⟩ := qc (𝟙 N) k S₂ T hT
    have a : Diagram (c • 𝟙 N) k g₂ S₁ T := by
      simpa only [Category.comp_id, Category.id_comp] using q8 _ _ k h c₂
    rw [qZ F S₁ g₁ c₁, qZ F S₂ g₂ c₂, ← qY]
    exact z0 F a (qU F c k c₁)
  · intro h
    obtain ⟨g, hg⟩ := z1 F x
    let U₁ := qm k T g
    let U₂ := qm k T (c • g)
    refine ⟨U₁, U₂, (qV F N X k).injective ?_, (qV F N X k).injective ?_,
      qo _ k (qU F c k (qn k T g))⟩
    · exact (qZ F U₁ g (qn k T g)).trans hg.symm
    · rw [qZ F U₂ (c • g) (qn k T _), qY, h, hg]

end LinearComparison

end OMA.S_mo_486103

open OMA.S_mo_486103 in
theorem OMA.solution : type_of% @OMA.S_mo_486103.main := by
  intro F _ A _ _ M₁ M₂ n _
  exact ⟨qV F M₂ M₁ (n - 1), z2 F, z3 F⟩
