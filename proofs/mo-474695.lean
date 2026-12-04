import OMAStatements.S_mo_474695

open OMA.S_mo_474695

namespace OMAConnectives

universe u v w

def C (p : Bool) : BoolOps := fun n =>
  {f | (∀ b, f b ≠ p) ∨ ∃ S : Set (Fin n), ∀ b, f b = p ↔ ∀ i ∈ S, b i = p}

lemma cClone (p : Bool) : IsClone (C p) := by
  classical
  constructor
  · intro n i
    exact Or.inr ⟨{i}, by simp⟩
  · intro k n f hf g hg
    rcases hf with hf | ⟨S, hS⟩
    · exact Or.inl fun b => hf _
    by_cases H : ∀ i ∈ S, ∃ T : Set (Fin n), ∀ b, g i b = p ↔ ∀ j ∈ T, b j = p
    · choose T hT using H
      refine Or.inr ⟨{j | ∃ i, ∃ hi : i ∈ S, j ∈ T i hi}, ?_⟩
      intro b
      rw [hS]
      constructor
      · rintro h j ⟨i, hi, hj⟩
        exact (hT i hi b).mp (h i hi) j hj
      · intro h i hi
        exact (hT i hi b).mpr fun j hj => h j ⟨i, hi, hj⟩
    · refine Or.inl fun b hb => H ?_
      intro i hi
      rcases hg i with h | h
      · exact (h b ((hS _).mp hb i hi)).elim
      · exact h

lemma both {n : ℕ} {f : (Fin n → Bool) → Bool} (ht : f ∈ C true n)
    (hf : f ∈ C false n) : (∃ b : Bool, ∀ x, f x = b) ∨ ∃ i, ∀ x, f x = x i := by
  classical
  rcases ht with ht | ⟨S, hs⟩
  · exact Or.inl ⟨false, fun x => by simpa using ht x⟩
  rcases hf with hf | ⟨T, ht⟩
  · exact Or.inl ⟨true, fun x => by simpa using hf x⟩
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    let x : Fin n → Bool := fun j => if j = i then false else true
    have hfx : f x = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := (hs x).mp h i hi
      simp [x] at this
    have hsub : ∀ j ∈ T, j = i := by
      intro j hj
      have := (ht x).mp hfx j hj
      simpa [x] using this
    by_cases hTi : i ∈ T
    · refine Or.inr ⟨i, fun b => ?_⟩
      have e : f b = false ↔ b i = false := by
        rw [ht]
        exact ⟨fun h => h i hTi, fun h j hj => (hsub j hj).symm ▸ h⟩
      cases h₁ : f b <;> cases h₂ : b i <;> simp_all
    · refine Or.inl ⟨false, fun b => (ht b).mpr ?_⟩
      exact fun j hj => False.elim (hTi (hsub j hj ▸ hj))
  · refine Or.inl ⟨true, fun b => (hs b).mpr ?_⟩
    exact fun i hi => False.elim (hS ⟨i, hi⟩)

abbrev M : Type u := ULift ℕ

def Lang : FirstOrder.Language.{v,w} where
  Functions _ := PEmpty
  Relations k := ULift {_r : Set (Fin k → ℕ) // k = 2}

instance : Lang.{v,w}.Structure M.{u} where
  funMap f := PEmpty.elim f
  RelMap r x := (fun i => (x i).down) ∈ r.down.val

abbrev V (m : ℕ) := M.{u} ⊕ Fin m

def ev {m : ℕ} (x : Fin m → M.{u}) (t : V.{u} m) : M.{u} := Sum.elim id x t

def sign (p : Bool) {m : ℕ} (P : Set (Fin m → M.{u})) : Set (Fin m → M.{u}) :=
  {x | (x ∈ P ↔ p = true)}

abbrev SD (p : Bool) {m : ℕ} (P : Set (Fin m → M.{u})) :=
  CloneDefinable Lang.{v,w} (C p) (sign p P)

lemma signedAtom (p : Bool) {m : ℕ} (r : Set (Fin 2 → M.{u})) (t : Fin 2 → V.{u} m) :
    SD.{u,v,w} p {x | (fun i => ev x (t i)) ∈ r} := by
  intro D he hr ho ha hx
  exact hr m 2 (ULift.up ⟨{y | ((fun i => ULift.up (y i)) ∈ r ↔ p = true)}, rfl⟩)
    (fun i => FirstOrder.Language.Term.var (t i))

lemma signedAll (p : Bool) {m k : ℕ} (R : Fin k → Set (Fin m → M.{u}))
    (hR : ∀ i, SD.{u,v,w} p (R i)) : SD.{u,v,w} p {x | ∀ i, x ∈ R i} := by
  classical
  let f : (Fin k → Bool) → Bool := fun b => if ∀ i, b i = p then p else !p
  have heq (b) : f b = p ↔ ∀ i, b i = p := by
    cases p <;> simp [f]
  have hf : f ∈ C p k := Or.inr ⟨Set.univ, by simpa using heq⟩
  intro D hh hr ho ha hx
  have H := ho m k f hf (fun i => sign p (R i)) (fun i => hR i D hh hr ho ha hx)
  convert H using 1
  ext x
  change ((∀ i, x ∈ R i) ↔ p = true) ↔
    (∃ b, f b = true ∧ ∀ i, b i = true ↔ (x ∈ R i ↔ p = true))
  have aux (b : Fin k → Bool) (hb : ∀ i, b i = true ↔ (x ∈ R i ↔ p = true)) (i) :
      b i = p ↔ x ∈ R i := by
    have hi := hb i
    cases p <;> cases h : b i <;> simp_all
  have aux' (b : Fin k → Bool) (hb : ∀ i, b i = true ↔ (x ∈ R i ↔ p = true)) :
      f b = true ↔ ((∀ i, x ∈ R i) ↔ p = true) := by
    have H : f b = p ↔ ∀ i, x ∈ R i := (heq b).trans (forall_congr' (aux b hb))
    cases p <;> cases h : f b <;> simp_all
  constructor
  · intro h
    let b : Fin k → Bool := fun i => if (x ∈ R i ↔ p = true) then true else false
    have hb : ∀ i, b i = true ↔ (x ∈ R i ↔ p = true) := by
      intro i
      by_cases hi : (x ∈ R i ↔ p = true)
      · exact iff_of_true (if_pos hi) hi
      · exact iff_of_false (by simp only [b, if_neg hi, Bool.false_eq_true, not_false_eq_true]) hi
    exact ⟨b, (aux' b hb).mpr h, hb⟩
  · rintro ⟨b, h, hb⟩
    exact (aux' b hb).mp h

lemma signedEx (p : Bool) {m : ℕ} (R : Set (Fin (m + 1) → M.{u}))
    (hR : SD.{u,v,w} p R) : SD.{u,v,w} p {x | ∃ a : M.{u}, Fin.snoc x a ∈ R} := by
  intro D he hr ho ha hx
  cases p
  · have H := ha m _ (hR D he hr ho ha hx)
    convert H using 1
    ext x
    classical
    simp [sign]
  · have H := hx m _ (hR D he hr ho ha hx)
    convert H using 1
    ext x
    simp [sign]

lemma signedAny (p : Bool) {n : ℕ} (s : Set (Fin n → M.{u})) : SD.{u,v,w} p s := by
  classical
  let g (y : M.{u}) : Fin n → M.{u} :=
    fun i => ULift.up (((Encodable.decode (α := Fin n → ℕ) y.down).getD (fun _ => 0)) i)
  have hg (x : Fin n → M.{u}) : ∃ y, g y = x := by
    refine ⟨ULift.up (Encodable.encode fun i => (x i).down), ?_⟩
    funext i
    simp [g, Encodable.encodek]
  let R : Fin (n + 1) → Set (Fin (n + 1) → M.{u}) := Fin.snoc
    (fun i => {z | g (z (Fin.last n)) i = z i.castSucc})
    {z | g (z (Fin.last n)) ∈ s}
  have hR (i) : SD.{u,v,w} p (R i) := by
    induction i using Fin.lastCases with
    | last =>
      simpa [R, ev] using
        (signedAtom.{u,v,w} p {r | g (r 0) ∈ s} (fun _ => Sum.inr (Fin.last n)))
    | cast j =>
      simpa [R, ev] using (signedAtom.{u,v,w} p {r | g (r 0) j = r 1}
        (![Sum.inr (Fin.last n), Sum.inr j.castSucc]))
  have H := signedEx p _ (signedAll p R hR)
  convert H using 1
  ext x
  change x ∈ s ↔ ∃ a : M.{u}, ∀ i, Fin.snoc x a ∈ R i
  simp only [Fin.forall_fin_succ', R, Fin.snoc_castSucc, Set.mem_ofPred_eq, Fin.snoc_last]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := hg x
    exact ⟨a, congrFun ha, ha ▸ hx⟩
  · rintro ⟨a, h, ha⟩
    rwa [funext h] at ha

lemma cStrong (p : Bool) : Strong Lang.{v,w} M.{u} (C p) := by
  intro n s hs
  cases p
  · simpa [sign, SD] using signedAny.{u,v,w} false sᶜ
  · simpa [sign, SD] using signedAny.{u,v,w} true s

def small (m : ℕ) (R : Set (Fin m → M.{u})) : Prop :=
  ∃ t : Fin 2 → V.{u} m, ∀ x y : Fin m → M.{u},
    (∀ i, ev x (t i) = ev y (t i)) → (x ∈ R ↔ y ∈ R)

lemma termVar {m : ℕ} (t : Lang.{v,w}.Term (V.{u} m)) : ∃ a, t = FirstOrder.Language.Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f ts => exact PEmpty.elim f

lemma smallQuant {m : ℕ} {P : Set (Fin (m + 1) → M.{u})} (hP : small (m + 1) P)
    (Q : (M.{u} → Prop) → Prop) : small m {x | Q (fun z => Fin.snoc x z ∈ P)} := by
  obtain ⟨t, ht⟩ := hP
  let drop : V.{u} (m + 1) → V.{u} m :=
    Sum.elim Sum.inl (Fin.lastCases (Sum.inl (ULift.up 0)) Sum.inr)
  refine ⟨drop ∘ t, fun x y hxy => Iff.of_eq (congrArg Q (funext fun z => propext ?_))⟩
  apply ht
  intro i
  specialize hxy i
  cases h : t i with
  | inl a => rfl
  | inr j =>
    induction j using Fin.lastCases with
    | last => simp [ev]
    | cast j => simpa [h, ev, drop] using hxy

lemma survives {B : BoolOps} (H : ∀ k (f : (Fin k → Bool) → Bool), f ∈ B k →
    (∃ b : Bool, ∀ x, f x = b) ∨ ∃ i, ∀ x, f x = x i)
    {n : ℕ} {R : Set (Fin n → M.{u})} (h : CloneDefinable Lang.{v,w} B R) : small n R := by
  apply h small
  · intro m t u
    obtain ⟨a, rfl⟩ := termVar t
    obtain ⟨b, rfl⟩ := termVar u
    refine ⟨![a,b], fun x y e => ?_⟩
    change (ev x a = ev x b) ↔ (ev y a = ev y b)
    rw [show ev x a = ev y a from e 0, show ev x b = ev y b from e 1]
  · intro m k r t
    obtain hk : k = 2 := r.down.property
    subst k
    choose a ha using fun i => termVar (t i)
    refine ⟨a, fun x y e => ?_⟩
    simp only [ha, Set.mem_ofPred_eq, FirstOrder.Language.Term.realize_var]
    exact Iff.of_eq (congrArg (FirstOrder.Language.Structure.RelMap r) (funext e))
  · intro m k f hf P hP
    classical
    have val (x : Fin m → M.{u}) : ∃ b : Fin k → Bool, ∀ i, b i = true ↔ x ∈ P i :=
      ⟨fun i => if x ∈ P i then true else false, fun i => by simp⟩
    rcases H k f hf with ⟨c, hc⟩ | ⟨i, hi⟩
    · refine ⟨fun _ => Sum.inl (ULift.up 0), fun x y _ => ?_⟩
      have hcon (z : Fin m → M.{u}) : (∃ b, f b = true ∧ ∀ j, b j = true ↔ z ∈ P j) ↔ c = true := by
        obtain ⟨b, hb⟩ := val z
        simp only [hc]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨b, h, hb⟩⟩
      exact (hcon x).trans (hcon y).symm
    · have hproj (z : Fin m → M.{u}) : (∃ b, f b = true ∧ ∀ j, b j = true ↔ z ∈ P j) ↔ z ∈ P i := by
        obtain ⟨b, hb⟩ := val z
        simp only [hi]
        exact ⟨fun ⟨b', h, hh⟩ => (hh i).mp h, fun h => ⟨b, (hb i).mpr h, hb⟩⟩
      obtain ⟨a, ha⟩ := hP i
      exact ⟨a, fun x y e => (hproj x).trans ((ha x y e).trans (hproj y).symm)⟩
  · intro m P hP
    exact smallQuant hP (fun f => ∀ z, f z)
  · intro m P hP
    exact smallQuant hP (fun f => ∃ z, f z)

def testRel : Set (Fin 3 → M.{u}) := {x | ∀ i, x i = ULift.up 0}

lemma testNotSmall : ¬ small 3 (testRel.{u}) := by
  classical
  rintro ⟨t, ht⟩
  let f : Fin 2 → Fin 3 := fun i => Sum.elim (fun _ => 0) id (t i)
  have hc : (Finset.univ.image f).card ≤ 2 := Finset.card_image_le.trans (by simp)
  have hj : ∃ j, j ∉ Finset.univ.image f := by
    by_contra! hh
    have hle := Finset.card_le_card (show Finset.univ ⊆ Finset.univ.image f from fun j _ => hh j)
    simp at hle
    omega
  obtain ⟨j, hj⟩ := hj
  let x : Fin 3 → M.{u} := fun _ => ULift.up 0
  let y : Fin 3 → M.{u} := fun i => if i = j then ULift.up 1 else ULift.up 0
  have e (i) : ev x (t i) = ev y (t i) := by
    cases h : t i with
    | inl a => rfl
    | inr k =>
      have hk : k ≠ j := by
        intro hk
        exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [f, h, hk]⟩)
      simp [ev, x, y, hk]
  have h : y ∈ testRel := (ht x y e).mp (fun _ => rfl)
  have hy : y j = ULift.up 0 := h j
  simp [y] at hy

lemma testDef : Set.Definable (Set.univ : Set M.{u}) Lang.{v,w} testRel := by
  classical
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨FirstOrder.Language.Formula.iInf (fun i : Fin 3 =>
    (FirstOrder.Language.Term.var (Sum.inr i)).equal
      (FirstOrder.Language.Term.var (Sum.inl ⟨ULift.up 0, Set.mem_univ _⟩))), ?_⟩
  ext x
  simp [testRel, FirstOrder.Language.Formula.realize_iInf]

lemma intersectionNotStrong : ¬ Strong Lang.{v,w} M.{u} (strongIntersection Lang.{v,w} M.{u}) := by
  intro hs
  apply testNotSmall
  apply survives (h := hs 3 testRel testDef)
  intro k f hf
  exact both (hf (C true) (cClone true) (cStrong true)) (hf (C false) (cClone false) (cStrong false))

end OMAConnectives

open OMAConnectives in
theorem OMA.solution : type_of% @OMA.S_mo_474695.main := by
  intro h
  exact intersectionNotStrong (h Lang M)