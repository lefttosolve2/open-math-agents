import OMAStatements.S_mo_509575

open FirstOrder.Language OMA.S_mo_509575
namespace OMA.CardProof
universe w
section
variable {M : Type w} [Lang.Structure M]

abbrev N (x : M) : Prop := Structure.RelMap (L := Lang) (n := 1) () ![x]
abbrev E (x X : M) : Prop := Structure.RelMap (L := Lang) (n := 2) false ![x, X]
abbrev C (X a : M) : Prop := Structure.RelMap (L := Lang) (n := 2) true ![X, a]
abbrev P (Y X : M) : Prop := (∀ y, N y → E y Y → E y X) ∧ ∃ x, N x ∧ E x X ∧ ¬ E x Y
abbrev L (a b : M) : Prop := ∃ X, ¬ N X ∧ ∃ Y, ¬ N Y ∧ P Y X ∧ C Y a ∧ C X b
abbrev B (X : M) : Prop := ∃ n, N n ∧ ∀ y, N y → E y X → ¬ L n y

lemma ratom {α : Type} {k : ℕ} (v : α → M) (r : Lang.Relations k) (t : Fin k → α) :
    (atomF r t).Realize v ↔ Structure.RelMap r (v ∘ t) := Iff.rfl

@[local simp] lemma rnum {α : Type} (v : α → M) x : (numF x).Realize v ↔ N (v x) := by
  rw [numF, ratom, N]; suffices v ∘ ![x] = ![v x] by rw [this]
  funext i; fin_cases i; rfl
@[local simp] lemma rmem {α : Type} (v : α → M) x X : (memF x X).Realize v ↔ E (v x) (v X) := by
  rw [memF, ratom, E]; suffices v ∘ ![x, X] = ![v x, v X] by rw [this]
  funext i; fin_cases i <;> rfl
@[local simp] lemma rcard {α : Type} (v : α → M) X a : (cardF X a).Realize v ↔ C (v X) (v a) := by
  rw [cardF, ratom, C]; suffices v ∘ ![X, a] = ![v X, v a] by rw [this]
  funext i; fin_cases i <;> rfl
@[local simp] lemma req {α : Type} (v : α → M) x y : (eqF x y).Realize v ↔ v x = v y := Iff.rfl

@[local simp] lemma rall {α : Type} (v : α → M) (p : Binder α) :
    (allF p).Realize v ↔ ∀ x, (p Sum.inl (Sum.inr ())).Realize (Sum.elim v (fun _ => x)) := by
  rw [allF, Formula.realize_iAlls]
  constructor
  · intro h x; exact h (fun _ => x)
  · intro h i
    have hi : (fun _ : Unit => i ()) = i := by funext u; cases u; rfl
    rw [← hi]; exact h (i ())

@[local simp] lemma rex {α : Type} (v : α → M) (p : Binder α) :
    (exF p).Realize v ↔ ∃ x, (p Sum.inl (Sum.inr ())).Realize (Sum.elim v (fun _ => x)) := by
  classical
  simp [exF]

@[local simp] lemma rproper {α : Type} (v : α → M) Y X : (properF Y X).Realize v ↔ P (v Y) (v X) := by
  simp [properF, allSort, exSort, sortF]

@[local simp] lemma rlt {α : Type} (v : α → M) a b : (ltF a b).Realize v ↔ L (v a) (v b) := by
  simp [ltF, exSort, sortF, L, and_assoc]

abbrev vals {k : ℕ} (p : Fin k → M) (n y : M) : CompVars k → M :=
  Sum.elim p (Sum.elim (fun _ => n) (fun _ => y))
abbrev body {k : ℕ} (φ : Form (CompVars k)) (p : Fin k → M) (n X : M) : Prop :=
  ∀ y, N y → (E y X ↔ ¬ L n y ∧ φ.Realize (vals p n y))

@[local simp] lemma rbody {α : Type} {k : ℕ} (v : α → M) (φ : Form (CompVars k))
    (p : Fin k → α) (n X : α) : (compBody φ p n X).Realize v ↔ body φ (v ∘ p) (v n) (v X) := by
  have h (y : M) : (Sum.elim v (fun _ : Unit => y)) ∘
      Sum.elim (fun i => Sum.inl (p i)) (Sum.elim (fun _ => Sum.inl n) (fun _ => Sum.inr ())) =
      vals (v ∘ p) (v n) y := by
    funext i; rcases i with i | (_ | _) <;> rfl
  simp only [compBody, allSort, sortF, ite_true, rall, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, rmem, rlt, rnum,
    Sum.elim_inl, Sum.elim_inr, h, body]
  exact forall_congr' fun y => imp_congr_right fun _ => ⟨fun q => ⟨q.1, q.2⟩, fun q => ⟨q.mp, q.mpr⟩⟩

set_option maxHeartbeats 1000000 in
lemma compSem (u : Bool) {k : ℕ} (φ : Form (CompVars k)) :
    (M ⊨ compAxiom u φ) ↔ ∀ (p : Fin k → M) n, N n → ∃ X, ¬ N X ∧
      body φ p n X ∧ (u = true → ∀ Y, ¬ N Y → body φ p n Y → Y = X) := by
  cases u <;> simp [Sentence.Realize, compAxiom, allSort, exSort, sortF, Function.comp_def]

lemma getAx {u : Bool} (h : (cardinalityTheory u).Model M) {σ : Lang.Sentence}
    (hm : σ ∈ cardinalityTheory u) : M ⊨ σ := h.realize_of_mem σ hm

lemma getComp {u : Bool} (h : (cardinalityTheory u).Model M) {k : ℕ} (φ : Form (CompVars k))
    (p : Fin k → M) (n : M) (hn : N n) : ∃ X, ¬ N X ∧ body φ p n X ∧
      (u = true → ∀ Y, ¬ N Y → body φ p n Y → Y = X) :=
  (compSem u φ).mp (getAx h (Set.mem_union_right _ ⟨k, φ, rfl⟩)) p n hn

lemma comprehension {u : Bool} (h : (cardinalityTheory u).Model M) {k : ℕ}
    (φ : Form (Fin k ⊕ Unit)) (p : Fin k → M) (n : M) (hn : N n) : ∃ X, ¬ N X ∧
      (∀ y, N y → (E y X ↔ ¬ L n y ∧ φ.Realize (Sum.elim p (fun _ => y)))) := by
  let g : Fin k ⊕ Unit → CompVars k := Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inr ()))
  obtain ⟨X, hX, hx, _⟩ := getComp h (φ.relabel g) p n hn
  refine ⟨X, hX, fun y hy => ?_⟩
  have he : vals p n y ∘ g = Sum.elim p (fun _ => y) := by funext i; cases i <;> rfl
  simpa only [Formula.realize_relabel, he] using hx y hy

lemma getAct {u : Bool} (h : (cardinalityTheory u).Model M) :
    ∀ (X : M), ¬ N X → ∀ a, N a → (∃ b, N b ∧ C X b ∧ L a b) → ∃ Y, ¬ N Y ∧ P Y X ∧ C Y a := by
  have hh : M ⊨ actuationAxiom := getAx h (by simp [cardinalityTheory])
  simpa [Sentence.Realize, actuationAxiom, allSort, exSort, sortF] using hh

lemma getType {u : Bool} (h : (cardinalityTheory u).Model M) :
    ∀ (x y : M), (E x y → N x ∧ ¬ N y) ∧ (C x y → ¬ N x ∧ N y) := by
  have hh : M ⊨ typingAxiom := getAx h (by simp [cardinalityTheory])
  simpa [Sentence.Realize, typingAxiom] using hh

lemma getCard {u : Bool} (h : (cardinalityTheory u).Model M) :
    ∀ (X : M), ¬ N X → ∃ a, N a ∧ C X a ∧ (∀ b, N b → C X b → b = a) := by
  have hh : M ⊨ cardinalityAxiom := getAx h (by simp [cardinalityTheory])
  simpa [Sentence.Realize, cardinalityAxiom, allSort, exSort, sortF] using hh

lemma getIrr {u : Bool} (h : (cardinalityTheory u).Model M) : ∀ (a : M), N a → ¬ L a a := by
  have hh : M ⊨ irreflexiveAxiom := getAx h (by simp [cardinalityTheory])
  simpa [Sentence.Realize, irreflexiveAxiom, allSort, sortF] using hh

lemma getOrd (h : (cardinalityTheory true).Model M) : ∀ (X : M), ¬ N X →
    (∃ Z, ¬ N Z ∧ (∀ x, N x → ¬ E x Z) ∧ X ≠ Z) →
    ∃ y, N y ∧ E y X ∧ ∀ z, N z → E z X → L y z ∨ y = z := by
  have hh : M ⊨ orderAxiom true := getAx h (by simp [cardinalityTheory])
  simpa [Sentence.Realize, orderAxiom, allSort, exSort, sortF] using hh

lemma ord (h : (cardinalityTheory true).Model M) {X x : M} (hX : ¬ N X) (hx : N x) (he : E x X) :
    ∃ y, N y ∧ E y X ∧ ∀ z, N z → E z X → L y z ∨ y = z := by
  obtain ⟨Z, hZ, hz⟩ := comprehension h (k := 0) ⊥ Fin.elim0 x hx
  have hz' (y : M) (hy : N y) : ¬ E y Z := by simpa using hz y hy
  exact getOrd h X hX ⟨Z, hZ, hz', fun e => hz' x hx (e ▸ he)⟩

lemma transL {u : Bool} (h : (cardinalityTheory u).Model M) {a b c : M}
    (hab : L a b) (hbc : L b c) : L a c := by
  obtain ⟨X, hX, Y, hY, hp, hyb, hxc⟩ := hbc
  have ha : N a := by
    obtain ⟨_, _, V, _, _, hva, _⟩ := hab
    exact ((getType h V a).2 hva).2
  obtain ⟨Z, hZ, hq, hza⟩ := getAct h Y hY a ha ⟨b, ((getType h Y b).2 hyb).2, hyb, hab⟩
  exact ⟨X, hX, Z, hZ, ⟨fun x hn hx => hp.1 x hn (hq.1 x hn hx),
    hp.2.imp fun x ⟨hn, hx, hy⟩ => ⟨hn, hx, fun hz => hy (hq.1 x hn hz)⟩⟩, hza, hxc⟩

lemma trich (h : (cardinalityTheory true).Model M) {a b : M} (ha : N a) (hb : N b) :
    L a b ∨ a = b ∨ L b a := by
  classical
  by_cases hlt : L a b
  · exact Or.inl hlt
  by_cases he : a = b
  · exact Or.inr (Or.inl he)
  let φ : Form (Fin 2 ⊕ Unit) := eqF (.inr ()) (.inl 0) ⊔ eqF (.inr ()) (.inl 1)
  obtain ⟨X, hX, hw⟩ := comprehension h φ ![a, b] a ha
  have hw' (y : M) (hy : N y) : E y X ↔ ¬ L a y ∧ (y = a ∨ y = b) := by
    simpa only [φ, Formula.realize_sup, req, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hw y hy
  have ea := (hw' a ha).mpr ⟨getIrr h a ha, Or.inl rfl⟩
  have eb := (hw' b hb).mpr ⟨hlt, Or.inr rfl⟩
  obtain ⟨y, hy, ey, hmin⟩ := ord h hX ha ea
  rcases ((hw' y hy).mp ey).2 with rfl | rfl
  · exact (hmin b hb eb).elim (fun q => (hlt q).elim) (fun q => (he q).elim)
  · exact Or.inr (Or.inr ((hmin a ha ea).resolve_right (Ne.symm he)))

lemma least (h : (cardinalityTheory true).Model M) {k : ℕ} (φ : Form (Fin k ⊕ Unit))
    (p : Fin k → M) (a : M) (ha : N a) (hp : φ.Realize (Sum.elim p (fun _ => a))) :
    ∃ b, N b ∧ φ.Realize (Sum.elim p (fun _ => b)) ∧
      ∀ c, N c → φ.Realize (Sum.elim p (fun _ => c)) → ¬ L c b := by
  classical
  obtain ⟨X, hX, hx⟩ := comprehension h φ p a ha
  have ea := (hx a ha).mpr ⟨getIrr h a ha, hp⟩
  obtain ⟨b, hb, eb, hmin⟩ := ord h hX ha ea
  obtain ⟨hnab, hpb⟩ := (hx b hb).mp eb
  refine ⟨b, hb, hpb, fun c hc hpc hcb => ?_⟩
  have ec := (hx c hc).mpr ⟨fun hac => hnab (transL h hac hcb), hpc⟩
  rcases hmin c hc ec with hbc | rfl
  · exact getIrr h b hb (transL h hbc hcb)
  · exact getIrr h b hb hcb

lemma boundedExt (h : (cardinalityTheory true).Model M) {X Y : M} (hX : ¬ N X) (hY : ¬ N Y)
    (hb : B X) (he : ∀ y, N y → (E y X ↔ E y Y)) : X = Y := by
  obtain ⟨a, ha, hb⟩ := hb
  let φ : Form (CompVars 1) := memF (.inr (.inr ())) (.inl 0)
  obtain ⟨Z, _, _, hu⟩ := getComp h φ ![X] a ha
  have hx : body φ ![X] a X := by
    intro y hy
    rw [rmem]
    change E y X ↔ ¬ L a y ∧ E y X
    exact ⟨fun e => ⟨hb y hy e, e⟩, And.right⟩
  have hy : body φ ![X] a Y := fun y hn => (he y hn).symm.trans (hx y hn)
  exact (hu rfl X hX hx).trans (hu rfl Y hY hy).symm

abbrev Cut (T X x : M) : Prop := ∀ y, N y → (E y T ↔ ¬ L x y ∧ E y X)
abbrev R (X d x : M) : Prop := E x X ∧ ∃ T, ¬ N T ∧ Cut T X x ∧ C T d
abbrev Over (X Y : M) : Prop := ∀ n, N n → ∃ x, N x ∧ L n x ∧ ∃ d, N d ∧ E d Y ∧ R X d x
abbrev Bad (X a b : M) : Prop := ∃ Y, ¬ N Y ∧ C Y b ∧
  (∀ y, N y → E y Y → ¬ L a y) ∧ Over X Y

noncomputable def cutF {α : Type} (T X x : α) : Form α :=
  allSort true fun e y => (memF y (e T)).iff ((ltF (e x) y).not ⊓ memF y (e X))
noncomputable def relF {α : Type} (X d x : α) : Form α :=
  memF x X ⊓ exSort false fun e T => cutF T (e X) (e x) ⊓ cardF T (e d)
noncomputable def overF {α : Type} (X Y : α) : Form α :=
  allSort true fun e n => exSort true fun f x => ltF (f n) x ⊓
    exSort true fun g d => memF d (g (f (e Y))) ⊓ relF (g (f (e X))) d (g x)
noncomputable def badF {α : Type} (X a b : α) : Form α :=
  exSort false fun e Y => cardF Y (e b) ⊓
    (allSort true fun f y => (memF y (f Y)).imp (ltF (f (e a)) y).not) ⊓ overF (e X) Y

@[local simp] lemma rcut {α : Type} (v : α → M) T X x : (cutF T X x).Realize v ↔ Cut (v T) (v X) (v x) := by
  simp [cutF, allSort, sortF, Cut]
@[local simp] lemma rrel {α : Type} (v : α → M) X d x : (relF X d x).Realize v ↔ R (v X) (v d) (v x) := by
  simp [relF, exSort, sortF, R]
@[local simp] lemma rover {α : Type} (v : α → M) X Y : (overF X Y).Realize v ↔ Over (v X) (v Y) := by
  simp [overF, allSort, exSort, sortF, Over]
@[local simp] lemma rbad {α : Type} (v : α → M) X a b : (badF X a b).Realize v ↔ Bad (v X) (v a) (v b) := by
  simp [badF, allSort, exSort, sortF, Bad, and_assoc]

lemma cutInj (h : (cardinalityTheory true).Model M) {X d x z : M} (hx : N x) (hz : N z)
    (rx : R X d x) (rz : R X d z) : x = z := by
  have noLt (x z : M) (hz : N z) (rx : R X d x) (rz : R X d z) (hlt : L x z) : False := by
    obtain ⟨_, T, hT, ht, htd⟩ := rx
    obtain ⟨ez, U, hU, hu, hud⟩ := rz
    have hp : P T U := ⟨fun y hy ey => (hu y hy).mpr
      ⟨fun hzy => ((ht y hy).mp ey).1 (transL h hlt hzy), ((ht y hy).mp ey).2⟩,
      z, hz, (hu z hz).mpr ⟨getIrr h z hz, ez⟩, fun e => ((ht z hz).mp e).1 hlt⟩
    exact getIrr h d ((getType h T d).2 htd).2 ⟨U, hU, T, hT, hp, htd, hud⟩
  rcases trich h hx hz with hlt | he | hgt
  · exact (noLt x z hz rx rz hlt).elim
  · exact he
  · exact (noLt z x hx rz rx hgt).elim

set_option maxHeartbeats 1600000 in
lemma allBounded (h : (cardinalityTheory true).Model M) {X : M} (hX : ¬ N X) : B X := by
  classical
  by_contra hB
  have unb (n : M) (hn : N n) : ∃ y, N y ∧ E y X ∧ L n y := by
    by_contra hc
    exact hB ⟨n, hn, fun y hy ey hylt => hc ⟨y, hy, ey, hylt⟩⟩
  obtain ⟨a, ha, hxa, _⟩ := getCard h X hX
  obtain ⟨Y, hY, hy⟩ := comprehension h (k := 0) ⊤ Fin.elim0 a ha
  have hy' (d : M) (hd : N d) : E d Y ↔ ¬ L a d := by
    exact (hy d hd).trans (and_iff_left (by simp))
  obtain ⟨b, hb, hyb, _⟩ := getCard h Y hY
  have hbad : Bad X a b := by
    refine ⟨Y, hY, hyb, fun d hd ed => (hy' d hd).mp ed, fun n hn => ?_⟩
    obtain ⟨x, hx, ex, hnx⟩ := unb n hn
    obtain ⟨T, hT, ht⟩ := comprehension h (memF (.inr ()) (.inl (0 : Fin 1))) ![X] x hx
    have ht' : Cut T X x := by
      intro y hy
      simpa only [rmem, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] using ht y hy
    obtain ⟨d, hd, htd, _⟩ := getCard h T hT
    obtain ⟨z, hz, ez, hxz⟩ := unb x hx
    have hda : L d a := ⟨X, hX, T, hT, ⟨fun y hy ey => ((ht' y hy).mp ey).2,
      z, hz, ez, fun e => ((ht' z hz).mp e).1 hxz⟩, htd, hxa⟩
    exact ⟨x, hx, hnx, d, hd, (hy' d hd).mpr (fun had => getIrr h a ha (transL h had hda)),
      ex, T, hT, ht', htd⟩
  let φ : Form (Fin 2 ⊕ Unit) := badF (.inl 0) (.inl 1) (.inr ())
  have rφ (c : M) : φ.Realize (Sum.elim ![X, a] (fun _ => c)) ↔ Bad X a c := by
    simp only [φ, rbad, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨b, hb, hp, hmin⟩ := least h φ ![X, a] b hb ((rφ b).mpr hbad)
  obtain ⟨Y, hY, hyb, hy, hov⟩ := (rφ b).mp hp
  obtain ⟨x₀, hx₀, _, d₀, hd₀, ed₀, hr₀⟩ := hov a ha
  let ψ : Form (Fin 2 ⊕ Unit) := memF (.inr ()) (.inl 0) ⊓ (eqF (.inr ()) (.inl 1)).not
  obtain ⟨Z, hZ, hz⟩ := comprehension h ψ ![Y, d₀] a ha
  have hz' (d : M) (hd : N d) : E d Z ↔ ¬ L a d ∧ E d Y ∧ d ≠ d₀ := by
    simpa only [ψ, Formula.realize_inf, Formula.realize_not, rmem, req,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] using hz d hd
  obtain ⟨c, hc, hzc, _⟩ := getCard h Z hZ
  have hcb : L c b := ⟨Y, hY, Z, hZ, ⟨fun d hd e => ((hz' d hd).mp e).2.1,
    d₀, hd₀, ed₀, fun e => ((hz' d₀ hd₀).mp e).2.2 rfl⟩, hzc, hyb⟩
  apply hmin c hc _ hcb
  apply (rφ c).mpr
  refine ⟨Z, hZ, hzc, fun d hd e => ((hz' d hd).mp e).1, fun n hn => ?_⟩
  have hu : ∃ m, N m ∧ ∀ x, L m x → L n x ∧ L x₀ x := by
    rcases trich h hn hx₀ with hlt | rfl | hgt
    · exact ⟨x₀, hx₀, fun x hmx => ⟨transL h hlt hmx, hmx⟩⟩
    · exact ⟨n, hn, fun x hmx => ⟨hmx, hmx⟩⟩
    · exact ⟨n, hn, fun x hmx => ⟨hmx, transL h hgt hmx⟩⟩
  obtain ⟨m, hm, hu⟩ := hu
  obtain ⟨x, hx, hmx, d, hd, ed, hr⟩ := hov m hm
  obtain ⟨hnx, hx₀x⟩ := hu x hmx
  have hne : d ≠ d₀ := by
    rintro rfl
    have he := cutInj h hx hx₀ hr hr₀
    exact getIrr h x₀ hx₀ (he ▸ hx₀x)
  exact ⟨x, hx, hnx, d, hd, (hz' d hd).mpr ⟨hy d hd ed, ed, hne⟩, hr⟩

variable (e : Lang.Equiv M M)
lemma autoN (x : M) : N (e x) ↔ N x := by
  simpa only [rnum, Function.comp_apply] using
    (StrongHomClass.realize_formula e (numF ()) (v := fun _ => x))
lemma autoE (x y : M) : E (e x) (e y) ↔ E x y := by
  simpa only [rmem, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (StrongHomClass.realize_formula e (memF (0 : Fin 2) 1) (v := ![x, y]))
lemma autoL (x y : M) : L (e x) (e y) ↔ L x y := by
  simpa only [rlt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (StrongHomClass.realize_formula e (ltF (0 : Fin 2) 1) (v := ![x, y]))

lemma noSwap (h : (cardinalityTheory true).Model M) {a b : M}
    (hne : a ≠ b) (eab : e a = b) (eba : e b = a) (fix : ∀ y, y ≠ a → y ≠ b → e y = y) : False := by
  have ha : ¬ N a := by
    intro ha
    have hb := (autoN e a).mpr ha
    rw [eab] at hb
    have flip : L a b ↔ L b a := by rw [← autoL e a b, eab, eba]
    rcases trich h ha hb with hab | he | hba
    · exact getIrr h a ha (transL h hab (flip.mp hab))
    · exact hne he
    · exact getIrr h a ha (transL h (flip.mpr hba) hba)
  have hb : ¬ N b := by
    rw [← eab, autoN e a]
    exact ha
  refine hne (boundedExt h ha hb (allBounded h ha) ?_)
  intro y hy
  have hf := fix y (fun q => ha (q ▸ hy)) (fun q => hb (q ▸ hy))
  simpa only [hf, eab] using (autoE e y a).symm
end

abbrev W := ℕ ⊕ (Finset ℕ × Bool)
abbrev W0 := ℕ ⊕ Finset ℕ

def eraseW : W → W0
  | .inl a => .inl a
  | .inr S => .inr S.1

def nW : W0 → Prop
  | .inl _ => True
  | .inr _ => False

def eW : W0 → W0 → Prop
  | .inl a, .inr S => a ∈ S
  | _, _ => False

def cW : W0 → W0 → Prop
  | .inr S, .inl a => S.card = a
  | _, _ => False

def relW : {k : ℕ} → Lang.Relations k → (Fin k → W0) → Prop
  | 0, r, _ => r.elim
  | 1, _, v => nW (v 0)
  | 2, r, v => if r then cW (v 0) (v 1) else eW (v 0) (v 1)
  | _ + 3, r, _ => r.elim

instance wStruct : Lang.Structure W where
  funMap f _ := f.elim
  RelMap r v := relW r (eraseW ∘ v)

lemma properW (Y X : Finset ℕ × Bool) : P (M := W) (.inr Y) (.inr X) ↔ Y.1 ⊂ X.1 := by
  constructor
  · rintro ⟨h, x, hx, he, hn⟩
    have hs : Y.1 ⊆ X.1 := fun n hn => h (.inl n) trivial hn
    apply (Finset.ssubset_iff_of_subset hs).mpr
    cases x with
    | inl a => exact ⟨a, he, hn⟩
    | inr S => exact False.elim hx
  · intro h
    have hs := h.subset
    obtain ⟨a, ha, hb⟩ := (Finset.ssubset_iff_of_subset hs).mp h
    exact ⟨fun y hy ey => by cases y with | inl i => exact hs ey | inr _ => exact False.elim hy,
      .inl a, trivial, ha, hb⟩

lemma ltW (a b : ℕ) : L (M := W) (.inl a) (.inl b) ↔ a < b := by
  constructor
  · rintro ⟨X, hX, Y, hY, hp, hca, hcb⟩
    cases X with
    | inl i => exact (hX trivial).elim
    | inr T =>
      cases Y with
      | inl i => exact (hY trivial).elim
      | inr S =>
        change S.1.card = a at hca
        change T.1.card = b at hcb
        rw [← hca, ← hcb]
        exact Finset.card_lt_card ((properW S T).mp hp)
  · intro h
    have hs : Finset.range a ⊆ Finset.range b := fun i hi =>
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans h)
    refine ⟨.inr (Finset.range b, false), id, .inr (Finset.range a, false), id, ?_, ?_, ?_⟩
    · exact (properW _ _).mpr ((Finset.ssubset_iff_of_subset hs).mpr
        ⟨a, Finset.mem_range.mpr h, fun hm => (Nat.lt_irrefl a) (Finset.mem_range.mp hm)⟩)
    · exact Finset.card_range a
    · exact Finset.card_range b

set_option maxHeartbeats 1600000 in
lemma weakModel : (cardinalityTheory false).Model W := by
  classical
  constructor
  intro σ hσ
  rcases hσ with hσ | ⟨k, φ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Sentence.Realize, sortsAxiom, Formula.realize_inf, rex, rnum, Formula.realize_not, Sum.elim_inr]
      exact ⟨⟨.inl 0, trivial⟩, ⟨.inr (∅, false), id⟩⟩
    · simp only [Sentence.Realize, typingAxiom, rall, Formula.realize_inf, Formula.realize_imp,
        Formula.realize_not, rmem, rnum, rcard, Sum.elim_inl, Sum.elim_inr]
      intro x y
      change (eW (eraseW x) (eraseW y) → nW (eraseW x) ∧ ¬ nW (eraseW y)) ∧
        (cW (eraseW x) (eraseW y) → ¬ nW (eraseW x) ∧ nW (eraseW y))
      cases x <;> cases y <;> simp [eraseW, nW, eW, cW]
    · simp only [Sentence.Realize, cardinalityAxiom, allSort, exSort, sortF, ite_true, Bool.false_eq_true,
        ite_false, rall, rex, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
        rnum, rcard, req, Sum.elim_inl, Sum.elim_inr]
      intro X hX
      cases X with
      | inl a => exact (hX trivial).elim
      | inr S =>
        refine ⟨.inl S.1.card, trivial, rfl, fun b hb he => ?_⟩
        cases b with
        | inl b => exact congrArg Sum.inl he.symm
        | inr T => exact False.elim hb
    · simp only [Sentence.Realize, numbersAxiom, allSort, exSort, sortF, ite_true, Bool.false_eq_true,
        ite_false, rall, rex, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
        rnum, rcard, Sum.elim_inl, Sum.elim_inr]
      intro a ha
      cases a with
      | inl a => exact ⟨.inr (Finset.range a, false), id, Finset.card_range a⟩
      | inr S => exact False.elim ha
    · simp only [Sentence.Realize, irreflexiveAxiom, allSort, sortF, ite_true, rall,
        Formula.realize_imp, Formula.realize_not, rnum, rlt, Sum.elim_inr]
      intro a ha
      cases a with
      | inl a => exact fun hh => Nat.lt_irrefl a ((ltW a a).mp hh)
      | inr S => exact False.elim ha
    · simp only [Sentence.Realize, actuationAxiom, allSort, exSort, sortF, ite_true, Bool.false_eq_true,
        ite_false, rall, rex, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
        rnum, rcard, rlt, rproper, Sum.elim_inl, Sum.elim_inr]
      intro X hX a ha ⟨b, hb, hxb, hlt⟩
      cases X with
      | inl n => exact (hX trivial).elim
      | inr S =>
        cases a with
        | inr T => exact False.elim ha
        | inl a =>
          cases b with
          | inr T => exact False.elim hb
          | inl b =>
            have hab : a < S.1.card := by rw [show S.1.card = b from hxb]; exact (ltW a b).mp hlt
            obtain ⟨T, hsub, hc⟩ := Finset.exists_subset_card_eq hab.le
            refine ⟨.inr (T, false), id, (properW _ _).mpr ?_, hc⟩
            apply Finset.ssubset_iff_subset_ne.mpr
            exact ⟨hsub, fun he => (Nat.ne_of_lt hab) (hc.symm.trans (congrArg Finset.card he))⟩
    · simp only [Sentence.Realize, orderAxiom, allSort, exSort, sortF, ite_true, Bool.false_eq_true,
        ite_false, rall, rex, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
        Formula.realize_sup, rnum, rmem, rlt, req, Sum.elim_inl, Sum.elim_inr]
      intro X hX ⟨x, hx, ex⟩
      cases X with
      | inl n => exact (hX trivial).elim
      | inr S =>
        cases x with
        | inr T => exact False.elim hx
        | inl a =>
          let hn : S.1.Nonempty := ⟨a, ex⟩
          refine ⟨.inl (S.1.min' hn), trivial, S.1.min'_mem hn, fun z hz ez => ?_⟩
          cases z with
          | inr T => exact False.elim hz
          | inl z =>
            rcases lt_or_eq_of_le (S.1.min'_le z ez) with hlt | he
            · exact Or.inl ((ltW _ _).mpr hlt)
            · exact Or.inr (congrArg Sum.inl he)
  · apply (compSem false φ).mpr
    intro p n hn
    cases n with
    | inr S => exact False.elim hn
    | inl n =>
      let T := (Finset.range (n + 1)).filter (fun y => φ.Realize (vals p (.inl n) (.inl y)))
      refine ⟨.inr (T, false), id, ?_, fun hf => by cases hf⟩
      intro y hy
      cases y with
      | inr S => exact False.elim hy
      | inl y =>
        change y ∈ T ↔ ¬ L (M := W) (.inl n) (.inl y) ∧ _
        rw [ltW]
        simp only [T, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, not_lt]

abbrev q0 : W := .inr (∅, false)
abbrev q1 : W := .inr (∅, true)
abbrev swapW : W ≃ W := _root_.Equiv.swap q0 q1

lemma eraseSwap (x : W) : eraseW (swapW x) = eraseW x := by
  rw [_root_.Equiv.swap_apply_def]
  split_ifs with h h'
  · rw [h]; rfl
  · rw [h']; rfl
  · rfl

def autoW : Lang.Equiv W W where
  toEquiv := swapW
  map_fun' f _ := f.elim
  map_rel' r v := by
    change relW r (eraseW ∘ (swapW ∘ v)) ↔ relW r (eraseW ∘ v)
    have he : eraseW ∘ (swapW ∘ v) = eraseW ∘ v := funext fun i => eraseSwap (v i)
    rw [he]

noncomputable def equivInterp {M : Type w} (S : Lang.Structure M) (I : Interpretation)
    (e : @FirstOrder.Language.Equiv Lang M M S S) :
    @FirstOrder.Language.Equiv Lang M M (interpret I S) (interpret I S) := by
  refine @FirstOrder.Language.Equiv.mk Lang M M (interpret I S) (interpret I S)
    (@FirstOrder.Language.Equiv.toEquiv Lang M M S S e) (fun f _ => f.elim) ?_
  intro n r v
  letI : Lang.Structure M := S
  exact StrongHomClass.realize_formula e (I n r)

lemma noInterpret (I : Interpretation) : ¬ ∀ (M : Type w) (S : Lang.Structure M),
    models (cardinalityTheory false) S → models (cardinalityTheory true) (interpret I S) := by
  intro h
  let f : W ≃ ULift.{w} W := _root_.Equiv.ulift.symm
  let S : Lang.Structure (ULift.{w} W) := f.inducedStructure
  let g : @FirstOrder.Language.Equiv Lang W (ULift.{w} W) wStruct S := f.inducedStructureEquiv
  have hw : models (cardinalityTheory false) S :=
    ⟨fun σ hσ => (StrongHomClass.realize_sentence g σ).mp (weakModel.realize_of_mem σ hσ)⟩
  have hs := h _ S hw
  let a : @FirstOrder.Language.Equiv Lang (ULift.{w} W) (ULift.{w} W) S S := by
    letI := S
    exact g.comp (autoW.comp g.symm)
  let e := equivInterp S I a
  letI := interpret I S
  change @Theory.Model Lang _ (interpret I S) (cardinalityTheory true) at hs
  have he (x : W) : e (f x) = f (swapW x) :=
    congrArg (fun y => f (swapW y)) (f.symm_apply_apply x)
  have hne : f q0 ≠ f q1 := fun hq => by
    have hh := f.injective hq
    cases hh
  refine @noSwap _ (interpret I S) e hs (f q0) (f q1) hne ?_ ?_ ?_
  · rw [he, _root_.Equiv.swap_apply_left]
  · rw [he, _root_.Equiv.swap_apply_right]
  · intro y h0 h1
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [he, _root_.Equiv.swap_apply_def, if_neg (fun hx => h0 (congrArg f hx)),
      if_neg (fun hx => h1 (congrArg f hx))]
end OMA.CardProof

theorem OMA.solution : type_of% @OMA.S_mo_509575.main := by
  rintro ⟨I, J, h⟩
  exact OMA.CardProof.noInterpret I (fun M S hs => ((h M S).1 hs).1)