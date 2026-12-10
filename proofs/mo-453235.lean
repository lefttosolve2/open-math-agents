import OMAStatements.S_mo_453235
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux453235
open OMA.S_mo_453235

variable {D : SmallCat}

def app : ∀ {a b c : D.Obj}, ZigZag D a b → ZigZag D b c → ZigZag D a c
  | _, _, _, .nil _, z2 => z2
  | _, _, _, .fwd f z, z2 => .fwd f (app z z2)
  | _, _, _, .bwd f z, z2 => .bwd f (app z z2)

def rev : ∀ {a b : D.Obj}, ZigZag D a b → ZigZag D b a
  | _, _, .nil a => .nil a
  | _, _, .fwd f z => app (rev z) (.bwd f (.nil _))
  | _, _, .bwd f z => app (rev z) (.fwd f (.nil _))

lemma eapp (X : SetDiagram D) {a b : D.Obj} {z1 : ZigZag D a b} {x : X.obj a} {y : X.obj b}
    (e1 : EltsZigZag X z1 x y) :
    ∀ {c : D.Obj} {z2 : ZigZag D b c} {w : X.obj c}, EltsZigZag X z2 y w →
      Nonempty (EltsZigZag X (app z1 z2) x w) := by
  induction e1 with
  | nil x => intro c z2 w e2; exact ⟨e2⟩
  | fwd f rest ih =>
    intro c z2 w e2
    obtain ⟨r⟩ := ih e2
    exact ⟨.fwd f r⟩
  | bwd f x' hx rest ih =>
    intro c z2 w e2
    obtain ⟨r⟩ := ih e2
    exact ⟨.bwd f x' hx r⟩

lemma erev (X : SetDiagram D) {a b : D.Obj} {z : ZigZag D a b} {x : X.obj a} {y : X.obj b}
    (e : EltsZigZag X z x y) : Nonempty (EltsZigZag X (rev z) y x) := by
  induction e with
  | nil x => exact ⟨.nil x⟩
  | @fwd a b c f z x y rest ih =>
    obtain ⟨r⟩ := ih
    exact eapp X r (.bwd f x rfl (.nil x))
  | @bwd a b c f z x y x' hx rest ih =>
    obtain ⟨r⟩ := ih
    have e2 : EltsZigZag X (.fwd f (.nil a)) x' x := .fwd f (by rw [hx]; exact .nil x)
    exact eapp X r e2

lemma isc_equiv (X : SetDiagram D) : Equivalence (InSameComponent X) := by
  refine ⟨fun p => ⟨.nil _, ⟨.nil _⟩⟩, ?_, ?_⟩
  · rintro p q ⟨z, ⟨e⟩⟩
    exact ⟨rev z, erev X e⟩
  · rintro p q r ⟨z1, ⟨e1⟩⟩ ⟨z2, ⟨e2⟩⟩
    exact ⟨app z1 z2, eapp X e1 e2⟩

lemma mk_eq (X : SetDiagram D) (p q : EltsObj X) :
    Quot.mk (InSameComponent X) p = Quot.mk (InSameComponent X) q ↔ InSameComponent X p q :=
  ⟨fun h => (isc_equiv X).eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

noncomputable def proj (X : SetDiagram D) (I : Type) (i : I) {a b : D.Obj} {w : ZigZag D a b}
    {y : (powerDiagram X I).obj a} {y' : (powerDiagram X I).obj b}
    (e : EltsZigZag (powerDiagram X I) w y y') : EltsZigZag X w (y i) (y' i) := by
  induction e with
  | nil u => exact .nil (u i)
  | fwd f _ ih => exact .fwd f ih
  | bwd f u' hu _ ih => exact .bwd f (u' i) (congrFun hu i) ih

lemma inv_nil (X : SetDiagram D) {a : D.Obj} {u v : X.obj a}
    (e : EltsZigZag X (.nil a) u v) : u = v := by
  cases e; rfl

lemma inv_fwd (X : SetDiagram D) {a b c : D.Obj} {f : D.Hom a b} {z : ZigZag D b c}
    {u : X.obj a} {v : X.obj c}
    (e : EltsZigZag X (.fwd f z) u v) : Nonempty (EltsZigZag X z (X.map f u) v) := by
  cases e with
  | fwd _ rest => exact ⟨rest⟩

lemma inv_bwd (X : SetDiagram D) {a b c : D.Obj} {f : D.Hom b a} {z : ZigZag D b c}
    {u : X.obj a} {v : X.obj c}
    (e : EltsZigZag X (.bwd f z) u v) : ∃ u' : X.obj b, X.map f u' = u ∧ Nonempty (EltsZigZag X z u' v) := by
  cases e with
  | bwd _ u' hu rest => exact ⟨u', hu, ⟨rest⟩⟩

lemma lift_pow (X : SetDiagram D) (I : Type) {a b : D.Obj} (z : ZigZag D a b) :
    ∀ (x : I → X.obj a) (x' : I → X.obj b), (∀ i, Nonempty (EltsZigZag X z (x i) (x' i))) →
      Nonempty (EltsZigZag (powerDiagram X I) z x x') := by
  induction z with
  | nil a =>
    intro x x' h
    have : x = x' := funext fun i => by obtain ⟨e⟩ := h i; exact inv_nil X e
    subst this
    exact ⟨.nil _⟩
  | fwd f z ih =>
    intro x x' h
    obtain ⟨r⟩ := ih (fun i => X.map f (x i)) x' (fun i => by obtain ⟨e⟩ := h i; exact inv_fwd X e)
    exact ⟨.fwd f r⟩
  | bwd f z ih =>
    intro x x' h
    have h' : ∀ i, ∃ u, X.map f u = x i ∧ Nonempty (EltsZigZag X z u (x' i)) := fun i => by
      obtain ⟨e⟩ := h i; exact inv_bwd X e
    choose u hu hr using h'
    obtain ⟨r⟩ := ih u x' hr
    exact ⟨.bwd (X := powerDiagram X I) f u (funext hu) r⟩

lemma part1 (X : SetDiagram D) (I : Type) :
    Function.Surjective (comparisonMap X I) ↔ AKVCondition1 X I := by
  constructor
  · intro hs d x
    obtain ⟨q, hq⟩ := hs (fun i => Quot.mk _ ⟨d i, x i⟩)
    induction q using Quot.ind
    rename_i p
    refine ⟨p.base, p.elem, fun i => ?_⟩
    have := congrFun hq i
    exact (isc_equiv X).symm ((mk_eq X _ _).mp this)
  · intro h t
    have : ∀ i, ∃ p : EltsObj X, Quot.mk (InSameComponent X) p = t i := fun i => Quot.exists_rep (t i)
    choose p hp using this
    obtain ⟨e, y, hy⟩ := h (fun i => (p i).base) (fun i => (p i).elem)
    refine ⟨Quot.mk _ ⟨e, y⟩, funext fun i => ?_⟩
    show Quot.mk _ ⟨e, y i⟩ = t i
    rw [← hp i]
    exact Quot.sound ((isc_equiv X).symm (hy i))

lemma part2 (X : SetDiagram D) (I : Type) :
    Function.Injective (comparisonMap X I) ↔ AKVCondition2 X I := by
  constructor
  · intro hi d d' x x' h
    have hc : comparisonMap X I (Quot.mk _ ⟨d, x⟩) = comparisonMap X I (Quot.mk _ ⟨d', x'⟩) :=
      funext fun i => Quot.sound (h i)
    have := (mk_eq (powerDiagram X I) _ _).mp (hi hc)
    obtain ⟨z, ⟨e⟩⟩ := this
    exact ⟨z, fun i => ⟨proj X I i e⟩⟩
  · intro h q1 q2 hq
    induction q1 using Quot.ind
    induction q2 using Quot.ind
    rename_i p1 p2
    have hh : ∀ i, InSameComponent X ⟨p1.base, p1.elem i⟩ ⟨p2.base, p2.elem i⟩ :=
      fun i => (mk_eq X _ _).mp (congrFun hq i)
    obtain ⟨z, hz⟩ := h p1.base p2.base p1.elem p2.elem hh
    exact Quot.sound ⟨z, lift_pow X I z _ _ hz⟩

lemma cospan (X : SetDiagram D) (I : Type) (hF : IsFilteredFor I D) {a c : D.Obj}
    {z : ZigZag D a c} {x : X.obj a} {y : X.obj c} (e : EltsZigZag X z x y) :
    ∃ (E : D.Obj) (f : D.Hom a E) (g : D.Hom c E), X.map f x = X.map g y := by
  induction e with
  | nil x => exact ⟨_, D.id _, D.id _, rfl⟩
  | fwd f rest ih =>
    obtain ⟨E, f', g, h⟩ := ih
    exact ⟨E, D.comp f' f, g, by rw [X.map_comp]; exact h⟩
  | @bwd a b c f z x y x' hx rest ih =>
    obtain ⟨e, f', g, hfg⟩ := ih
    obtain ⟨E, ⟨⟨p, q⟩⟩⟩ := hF.bin_cocone a e
    obtain ⟨c', h, hh⟩ := hF.bin_coeq (D.comp p f) (D.comp q f')
    refine ⟨c', D.comp h p, D.comp h (D.comp q g), ?_⟩
    calc X.map (D.comp h p) x = X.map (D.comp h p) (X.map f x') := by rw [hx]
      _ = X.map (D.comp (D.comp h p) f) x' := (X.map_comp _ _ _).symm
      _ = X.map (D.comp h (D.comp p f)) x' := by rw [D.comp_assoc]
      _ = X.map (D.comp h (D.comp q f')) x' := by rw [hh]
      _ = X.map (D.comp (D.comp h q) f') x' := by rw [D.comp_assoc]
      _ = X.map (D.comp h q) (X.map f' x') := X.map_comp _ _ _
      _ = X.map (D.comp h q) (X.map g y) := by rw [hfg]
      _ = X.map (D.comp (D.comp h q) g) y := (X.map_comp _ _ _).symm
      _ = X.map (D.comp h (D.comp q g)) y := by rw [D.comp_assoc]

lemma part4 (X : SetDiagram D) (I : Type) (hF : IsFilteredFor I D) :
    UniformLengthTwoZigZag X I ∧ AKVCondition1 X I := by
  refine ⟨fun d d' x x' h => ?_, fun d x => ?_⟩
  · have h' : ∀ i, ∃ (E : D.Obj) (f : D.Hom d E) (g : D.Hom d' E), X.map f (x i) = X.map g (x' i) := by
      intro i
      obtain ⟨z, ⟨e⟩⟩ := h i
      exact cospan X I hF e
    choose e f g heq using h'
    obtain ⟨E, ⟨k⟩⟩ := hF.fam_cocone e
    obtain ⟨c1, h1, hh1⟩ := hF.fam_coeq (fun i => D.comp (k i) (f i))
    obtain ⟨c2, h2, hh2⟩ := hF.fam_coeq (fun i => D.comp h1 (D.comp (k i) (g i)))
    by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      let F := D.comp h2 (D.comp h1 (D.comp (k i0) (f i0)))
      let G := D.comp h2 (D.comp h1 (D.comp (k i0) (g i0)))
      have key : ∀ i, X.map G (x' i) = X.map F (x i) := by
        intro i
        symm
        calc X.map F (x i) = X.map h2 (X.map (D.comp h1 (D.comp (k i0) (f i0))) (x i)) := X.map_comp _ _ _
          _ = X.map h2 (X.map (D.comp h1 (D.comp (k i) (f i))) (x i)) := by rw [hh1 i0 i]
          _ = X.map h2 (X.map h1 (X.map (k i) (X.map (f i) (x i)))) := by rw [X.map_comp, X.map_comp]
          _ = X.map h2 (X.map h1 (X.map (k i) (X.map (g i) (x' i)))) := by rw [heq i]
          _ = X.map h2 (X.map (D.comp h1 (D.comp (k i) (g i))) (x' i)) := by rw [X.map_comp, X.map_comp]
          _ = X.map (D.comp h2 (D.comp h1 (D.comp (k i) (g i)))) (x' i) := (X.map_comp _ _ _).symm
          _ = X.map G (x' i) := by rw [hh2 i i0]
      refine ⟨.fwd F (.bwd G (.nil d')), by simp [ZigZag.length], fun i => ⟨?_⟩⟩
      exact .fwd F (.bwd G (x' i) (key i) (.nil (x' i)))
    · obtain ⟨E, ⟨⟨p, q⟩⟩⟩ := hF.bin_cocone d d'
      exact ⟨.fwd p (.bwd q (.nil d')), by simp [ZigZag.length], fun i => absurd ⟨i⟩ hI⟩
  · obtain ⟨E, ⟨k⟩⟩ := hF.fam_cocone d
    exact ⟨E, fun i => X.map (k i) (x i), fun i => ⟨.fwd (k i) (.nil E), ⟨.fwd (k i) (.nil _)⟩⟩⟩

def nO (n : ℕ) : natPosetCat.Obj := n
def hO {a b : ℕ} (h : a ≤ b) : natPosetCat.Hom (nO a) (nO b) := ⟨h⟩
def tO {a : natPosetCat.Obj} (n : ℕ) : truncSubDiagram.obj a := n
def toN (a : natPosetCat.Obj) : ℕ := a
def vN {a : natPosetCat.Obj} (v : truncSubDiagram.obj a) : ℕ := v

def bound : ∀ {a b : natPosetCat.Obj}, ZigZag natPosetCat a b → ℕ
  | _, _, .nil _ => 0
  | _, _, @ZigZag.fwd _ a b _ _ z => (toN b - toN a) + bound z
  | _, _, .bwd _ z => bound z

lemma bound_spec {a b : natPosetCat.Obj} {z : ZigZag natPosetCat a b}
    {x : truncSubDiagram.obj a} {y : truncSubDiagram.obj b}
    (e : EltsZigZag truncSubDiagram z x y) : vN x ≤ vN y + bound z := by
  induction e with
  | nil x => simp [bound]
  | @fwd a b c f z x y rest ih =>
    have ih' : vN x - (toN b - toN a) ≤ vN y + bound z := ih
    show vN x ≤ vN y + ((toN b - toN a) + bound z)
    omega
  | @bwd a b c f z x y x' hx rest ih =>
    have hx' : vN x' - (toN a - toN b) = vN x := hx
    have ih' : vN x' ≤ vN y + bound z := ih
    show vN x ≤ vN y + bound z
    omega

end OMA.Aux453235

open OMA.S_mo_453235 OMA.Aux453235 in
/-- AKV criteria via zig-zag concatenation/reversal (so components form an equivalence) and lifting uniform zig-zags to the power diagram; filtered categories give length-2 cospans; truncated subtraction changes values by at most the step length, so no uniform zig-zag exists for (0,i)~(0,0). -/
theorem OMA.solution : type_of% @OMA.S_mo_453235.main := by
  have p3 : ∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsBijective (comparisonMap X I) ↔ AKVCondition1 X I ∧ AKVCondition2 X I := by
    intro D X I
    unfold IsBijective
    rw [part1, part2]
    exact And.comm
  have p4 : ∀ (D : SmallCat) (X : SetDiagram D) (I : Type),
      IsFilteredFor I D → UniformLengthTwoZigZag X I ∧ IsBijective (comparisonMap X I) := by
    intro D X I hF
    obtain ⟨hU, h1⟩ := part4 X I hF
    refine ⟨hU, (p3 D X I).mpr ⟨h1, fun d d' x x' h => ?_⟩⟩
    obtain ⟨z, _, hz⟩ := hU d d' x x' h
    exact ⟨z, hz⟩
  have A1 : AKVCondition1 truncSubDiagram Nat := by
    intro d x
    refine ⟨nO 0, fun _ => tO 0, fun i => ?_⟩
    refine ⟨.fwd (hO (Nat.le_add_right (d i) (x i)))
      (.bwd (hO (Nat.zero_le (Nat.add (d i) (x i)))) (.nil _)), ⟨?_⟩⟩
    refine .fwd _ (.bwd _ (tO 0) ?_ (.nil _))
    have key : ∀ m n : ℕ, 0 - (m + n - 0) = n - (m + n - m) := by intros; omega
    exact key (d i) (x i)
  have nA2 : ¬ AKVCondition2 truncSubDiagram Nat := by
    intro h
    have hc : ∀ i : ℕ, InSameComponent truncSubDiagram ⟨nO 0, tO i⟩ ⟨nO 0, tO 0⟩ := by
      intro i
      refine ⟨.fwd (hO (Nat.zero_le i)) (.bwd (hO (Nat.zero_le i)) (.nil _)), ⟨?_⟩⟩
      refine .fwd _ (.bwd _ (tO 0) ?_ (.nil _))
      have key : ∀ n : ℕ, 0 - (n - 0) = n - (n - 0) := by intros; omega
      exact key i
    obtain ⟨z, hz⟩ := h (nO 0) (nO 0) (fun i => tO i) (fun _ => tO 0) hc
    obtain ⟨e⟩ := hz (bound z + 1)
    have := bound_spec e
    change bound z + 1 ≤ 0 + bound z at this
    omega
  refine ⟨fun D X I => part1 X I, fun D X I => part2 X I, p3, p4, ⟨fun n X => ?_, A1,
    (part1 _ _).mpr A1, nA2, fun h => nA2 ((part2 _ _).mp h), fun h => nA2 ((p3 _ _ _).mp h).2⟩⟩
  refine (p4 _ X (Fin n) ?_).2
  refine ⟨⟨nO 0⟩, fun a b => ⟨nO (max (toN a) (toN b)), ⟨(⟨le_max_left (toN a) (toN b)⟩, ⟨le_max_right (toN a) (toN b)⟩)⟩⟩,
    fun f g => ⟨_, natPosetCat.id _, rfl⟩, fun f => ?_, fun u => ⟨_, natPosetCat.id _, fun i j => rfl⟩⟩
  exact ⟨nO (Finset.univ.sup (fun i => toN (f i))),
    ⟨fun i => ⟨Finset.le_sup (f := fun i => toN (f i)) (Finset.mem_univ i)⟩⟩⟩
