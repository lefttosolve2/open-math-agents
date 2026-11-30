import OMAStatements.S_mo_425043

-- Problem: Is there a minimal first-order model that has IP theory?
-- Upstream: formal-conjectures statements/mo-425043.lean:0 (declaration OMA.S_mo_425043.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.MinimalCube

open FirstOrder Set Filter

abbrev Cube (d : ℕ) := Fin d → Bool

def between {d : ℕ} (a b c : Cube d) : Prop :=
  ∀ i, a i = b i ∨ a i = c i

def localEq {X : Type} (a b : Option X) : Prop :=
  a ≠ none ∧ a = b

def localRel {d : ℕ} : Option (Cube d) → Option (Cube d) → Option (Cube d) → Prop
  | some a, some b, some c => between a b c
  | _, _, _ => False

def Atoms (α : Type) := (α → Prop) × (α → α → Prop) × (α → α → α → Prop)

def atoms {α : Type} {d : ℕ} (v : α → Option (Cube d)) : Atoms α :=
  (fun i => v i ≠ none, fun i j => localEq (v i) (v j),
    fun i j k => localRel (v i) (v j) (v k))

def append {α X : Type} {n : ℕ} (u : α ⊕ Fin n → X) (x : X) :
    α ⊕ Fin (n + 1) → X :=
  Sum.elim (u ∘ Sum.inl) (Fin.snoc (u ∘ Sum.inr) x)

theorem append_map {α X Y : Type} {n : ℕ} (f : X → Y) (u : α ⊕ Fin n → X) (x : X) :
    f ∘ append u x = append (f ∘ u) (f x) := by
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [append, Function.comp_def]
    · simp [append, Function.comp_def]

-- A successor profile records every one-coordinate extension, including absence.
def Profile (α : Type) : ℕ → ℕ → Type
  | 0, n => Atoms (α ⊕ Fin n)
  | q + 1, n => Profile α q n × Set (Profile α q (n + 1))

theorem finiteProfile (α : Type) [Finite α] (q n : ℕ) : Finite (Profile α q n) := by
  induction q generalizing n with
  | zero => unfold Profile Atoms; infer_instance
  | succ q ih =>
    have := ih n
    have := ih (n + 1)
    unfold Profile
    infer_instance

def profile {α : Type} {d : ℕ} : (q : ℕ) → {n : ℕ} →
    (α ⊕ Fin n → Option (Cube d)) → Profile α q n
  | 0, _, v => atoms v
  | q + 1, _, v => (profile q v, Set.range (fun x => profile q (append v x)))

theorem profile_down {α : Type} {n d e q : ℕ}
    {v : α ⊕ Fin n → Option (Cube d)} {w : α ⊕ Fin n → Option (Cube e)}
    (h : profile (q + 1) v = profile (q + 1) w) : profile q v = profile q w :=
  congrArg Prod.fst h

theorem profile_atoms {α : Type} {n d e q : ℕ}
    {v : α ⊕ Fin n → Option (Cube d)} {w : α ⊕ Fin n → Option (Cube e)}
    (h : profile q v = profile q w) : atoms v = atoms w := by
  induction q with
  | zero => exact h
  | succ q ih => exact ih (profile_down h)

theorem profile_extend {α : Type} {n d e q : ℕ}
    {v : α ⊕ Fin n → Option (Cube d)} {w : α ⊕ Fin n → Option (Cube e)}
    (h : profile (q + 1) v = profile (q + 1) w) (x : Option (Cube d)) :
    ∃ y, profile q (append v x) = profile q (append w y) := by
  have he := congrArg Prod.snd h
  change Set.range (fun z => profile q (append v z)) =
    Set.range (fun z => profile q (append w z)) at he
  have hx : profile q (append v x) ∈ Set.range (fun z => profile q (append v z)) :=
    ⟨x, rfl⟩
  rw [he] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.symm⟩

theorem profile_extend_presence {α : Type} {n d e q : ℕ}
    {v : α ⊕ Fin n → Option (Cube d)} {w : α ⊕ Fin n → Option (Cube e)}
    {x : Option (Cube d)} {y : Option (Cube e)}
    (h : profile q (append v x) = profile q (append w y)) :
    x ≠ none ↔ y ≠ none := by
  have he := congrArg (fun a : Atoms (α ⊕ Fin (n+1)) => a.1 (Sum.inr (Fin.last n)))
    (profile_atoms h)
  exact Iff.of_eq (by simpa [atoms, append] using he)

def flip {d : ℕ} (base target : Cube d) (a : Cube d) : Cube d :=
  fun i => if base i = target i then a i else !(a i)

theorem flip_flip {d : ℕ} (base target a : Cube d) :
    flip base target (flip base target a) = a := by
  funext i
  by_cases h : base i = target i <;> simp [flip, h]

theorem flip_base {d : ℕ} (base target : Cube d) : flip base target base = target := by
  funext i
  cases hb : base i <;> cases ht : target i <;> simp [flip, hb, ht]

theorem flip_between {d : ℕ} (base target a b c : Cube d) :
    between (flip base target a) (flip base target b) (flip base target c) ↔
      between a b c := by
  unfold between
  refine forall_congr' (fun i => ?_)
  by_cases h : base i = target i <;> simp [flip, h]

theorem profile_flip {α : Type} {d : ℕ} (base target : Cube d) (q : ℕ) {n : ℕ}
    (v : α ⊕ Fin n → Option (Cube d)) :
    profile q (Option.map (flip base target) ∘ v) = profile q v := by
  induction q generalizing n with
  | zero =>
    have hmap (a b : Option (Cube d)) :
        Option.map (flip base target) a = Option.map (flip base target) b ↔ a = b := by
      constructor
      · intro h
        simpa [Option.map_map, Function.comp_def, flip_flip] using
          congrArg (Option.map (flip base target)) h
      · exact congrArg _
    change atoms _ = atoms _
    refine Prod.ext (funext fun i => propext ?_) (Prod.ext
      (funext fun i => funext fun j => propext ?_)
      (funext fun i => funext fun j => funext fun k => propext ?_))
    · simp [atoms]
    · simp [atoms, localEq, hmap]
    · change localRel (Option.map _ (v i)) (Option.map _ (v j)) (Option.map _ (v k)) ↔ _
      cases hi : v i <;> cases hj : v j <;> cases hk : v k <;>
        simp [atoms, localRel, hi, hj, hk, flip_between]
  | succ q ih =>
    refine Prod.ext (ih v) ?_
    change Set.range (fun x => profile q (append (Option.map (flip base target) ∘ v) x)) =
      Set.range (fun x => profile q (append v x))
    have he (x : Option (Cube d)) :
        profile q (append (Option.map (flip base target) ∘ v)
          (Option.map (flip base target) x)) = profile q (append v x) := by
      rw [← append_map, ih]
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Option.map (flip base target) x, ?_⟩
      change profile q (append v (Option.map (flip base target) x)) = _
      rw [← he]
      simp [Option.map_map, Function.comp_def, flip_flip]
    · rintro ⟨x, rfl⟩
      exact ⟨Option.map (flip base target) x, he x⟩


abbrev Model (d : ℕ → ℕ) := (k : ℕ) × Cube (d k)

def localize {d : ℕ → ℕ} (k : ℕ) : Model d → Option (Cube (d k))
  | ⟨j, a⟩ => if h : j = k then some (h ▸ a) else none

@[simp] theorem localize_same {d : ℕ → ℕ} (k : ℕ) (x : Cube (d k)) :
    localize k (⟨k, x⟩ : Model d) = some x := by simp [localize]

theorem localize_other {d : ℕ → ℕ} {k : ℕ} {x : Model d} (h : x.1 ≠ k) :
    localize k x = none := by
  rcases x with ⟨j, x⟩
  simp [localize, h]

theorem eq_iff_localEq {d : ℕ → ℕ} (x y : Model d) :
    x = y ↔ ∃ k, localEq (localize k x) (localize k y) := by
  constructor
  · rintro rfl
    rcases x with ⟨j, x⟩
    exact ⟨j, by simp [localEq]⟩
  · rintro ⟨k, hk⟩
    have hx : x.1 = k := by
      by_contra h
      exact hk.1 (localize_other h)
    have hy : y.1 = k := by
      by_contra h
      exact hk.1 (hk.2.trans (localize_other h))
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    dsimp at hx hy
    subst i
    subst j
    exact congrArg (Sigma.mk k) (by simpa [localEq] using hk)

def modelRel {d : ℕ → ℕ} (x y z : Model d) : Prop :=
  ∃ k, localRel (localize k x) (localize k y) (localize k z)

inductive Relations : ℕ → Type
  | interval : Relations 3

def cubeLanguage : Language := ⟨fun _ => Empty, Relations⟩

instance modelStructure (d : ℕ → ℕ) : cubeLanguage.Structure (Model d) where
  funMap f := Empty.elim f
  RelMap r v := match r with
    | .interval => modelRel (v 0) (v 1) (v 2)

-- Compare the local profiles at corresponding blocks under a permutation.
def Compatible {d : ℕ → ℕ} (σ : ℕ ≃ ℕ) (q : ℕ) {α : Type} {n : ℕ}
    (v w : α ⊕ Fin n → Model d) : Prop :=
  ∀ k, profile q (localize k ∘ v) = profile q (localize (σ k) ∘ w)

theorem Compatible.symm {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {q : ℕ} {α : Type} {n : ℕ}
    {v w : α ⊕ Fin n → Model d} (h : Compatible σ q v w) :
    Compatible σ.symm q w v := by
  intro k
  have he := congrArg (fun j => profile q (localize j ∘ w)) (σ.apply_symm_apply k)
  exact he.symm.trans (h (σ.symm k)).symm

theorem Compatible.extend {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {q : ℕ} {α : Type} {n : ℕ}
    {v w : α ⊕ Fin n → Model d} (h : Compatible σ (q + 1) v w) (x : Model d) :
    ∃ y, Compatible σ q (append v x) (append w y) := by
  rcases x with ⟨i, c⟩
  obtain ⟨a, ha⟩ := profile_extend (h i) (some c)
  have hne : a ≠ none := (profile_extend_presence ha).mp (by simp)
  cases a with
  | none => exact (hne rfl).elim
  | some b =>
    refine ⟨⟨σ i, b⟩, fun k => ?_⟩
    rw [append_map, append_map]
    by_cases hk : k = i
    · subst k
      simpa only [localize_same] using ha
    · have hk' : σ i ≠ σ k := fun he => hk (σ.injective he).symm
      rw [localize_other (Ne.symm hk), localize_other hk']
      obtain ⟨a, ha⟩ := profile_extend (h k) none
      have he : a = none := by
        by_contra hne
        exact (profile_extend_presence ha).mpr hne rfl
      simpa only [he] using ha

theorem Compatible.equal {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {q : ℕ} {α : Type} {n : ℕ}
    {v w : α ⊕ Fin n → Model d} (h : Compatible σ q v w) (i j : α ⊕ Fin n) :
    v i = v j ↔ w i = w j := by
  rw [eq_iff_localEq, eq_iff_localEq]
  have he (k : ℕ) : localEq (localize k (v i)) (localize k (v j)) ↔
      localEq (localize (σ k) (w i)) (localize (σ k) (w j)) :=
    Iff.of_eq (congrArg (fun a : Atoms _ => a.2.1 i j) (profile_atoms (h k)))
  exact (exists_congr he).trans (σ.surjective.exists
    (p := fun k => localEq (localize k (w i)) (localize k (w j)))).symm

theorem Compatible.rel {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {q : ℕ} {α : Type} {n : ℕ}
    {v w : α ⊕ Fin n → Model d} (h : Compatible σ q v w) (i j k : α ⊕ Fin n) :
    modelRel (v i) (v j) (v k) ↔ modelRel (w i) (w j) (w k) := by
  have he (l : ℕ) : localRel (localize l (v i)) (localize l (v j)) (localize l (v k)) ↔
      localRel (localize (σ l) (w i)) (localize (σ l) (w j)) (localize (σ l) (w k)) :=
    Iff.of_eq (congrArg (fun a : Atoms _ => a.2.2 i j k) (profile_atoms (h l)))
  exact (exists_congr he).trans (σ.surjective.exists
    (p := fun l => localRel (localize l (w i)) (localize l (w j)) (localize l (w k)))).symm

def depth {α : Type} : {n : ℕ} → cubeLanguage.BoundedFormula α n → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => max (depth φ) (depth ψ)
  | _, .all φ => depth φ + 1

theorem Compatible.lower {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {p q : ℕ} {α : Type} {n : ℕ}
    {v w : α ⊕ Fin n → Model d} (h : Compatible σ q v w) (hp : p ≤ q) :
    Compatible σ p v w := by
  induction q with
  | zero => simpa [Nat.eq_zero_of_le_zero hp] using h
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hp with he | he
    · simpa only [he] using h
    · exact ih (fun k => profile_down (h k)) (Nat.le_of_lt_succ he)

theorem term_var {α : Type} (t : cubeLanguage.Term α) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

theorem realize_compatible {d : ℕ → ℕ} {σ : ℕ ≃ ℕ} {α : Type} {n : ℕ}
    (φ : cubeLanguage.BoundedFormula α n)
    {v w : α → Model d} {a b : Fin n → Model d}
    (h : Compatible σ (depth φ) (Sum.elim v a) (Sum.elim w b)) :
    φ.Realize v a ↔ φ.Realize w b := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    obtain ⟨i, rfl⟩ := term_var t
    obtain ⟨j, rfl⟩ := term_var u
    exact h.equal i j
  | rel r ts =>
    cases r with
    | interval =>
      choose f hf using fun i => term_var (ts i)
      have ht : ts = fun i => .var (f i) := funext hf
      subst ts
      exact h.rel (f 0) (f 1) (f 2)
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ (h.lower (le_max_left _ _))) (ihψ (h.lower (le_max_right _ _)))
  | all φ ih =>
    change (∀ x, φ.Realize v (Fin.snoc a x)) ↔ ∀ y, φ.Realize w (Fin.snoc b y)
    constructor
    · intro hv y
      obtain ⟨x, hx⟩ := h.symm.extend y
      exact (ih hx.symm).mp (hv x)
    · intro hw x
      obtain ⟨y, hy⟩ := h.extend x
      exact (ih hy).mpr (hw y)

open OMA.S_mo_425043

def onePoint {n d : ℕ} (x : Cube d) : (Fin n ⊕ Unit) ⊕ Fin 0 → Option (Cube d) :=
  Sum.elim (Sum.elim (fun _ => none) (fun _ => some x)) Fin.elim0

theorem profile_onePoint {n d : ℕ} (q : ℕ) (x : Cube d) :
    profile q (onePoint (n := n) x) = profile q (onePoint (d := d) (fun _ => false)) := by
  let z : Cube d := fun _ => false
  have h : Option.map (flip x z) ∘ onePoint (n := n) x = onePoint z := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · simp [onePoint, flip_base]
    · exact i.elim0
  rw [← h, profile_flip]

def signature (n q d : ℕ) : Profile (Fin n ⊕ Unit) q 0 × Profile (Fin n ⊕ Unit) q 0 :=
  (profile (d := d) q (fun _ => none), profile q (onePoint (d := d) (fun _ => false)))

-- The hyperfilter chooses one stable value for each finite signature.
theorem select_dimensions :
    ∃ d : ℕ → ℕ, (∀ j, j ≤ d j) ∧
      ∀ n q, ∀ i j, max n q ≤ i → max n q ≤ j →
        signature n q (d i) = signature n q (d j) := by
  have h (t : ℕ × ℕ) :
      ∃ a, ∀ᶠ m in hyperfilter ℕ, signature t.1 t.2 m = a := by
    have := finiteProfile (Fin t.1 ⊕ Unit) t.2 0
    exact Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun m => ⟨_, rfl⟩)
  choose a ha using h
  have hex (i : ℕ) : ∃ m, i ≤ m ∧
      ∀ t ∈ Finset.Iic (i, i), signature t.1 t.2 m = a t := by
    apply Eventually.exists (f := (hyperfilter ℕ : Filter ℕ))
    have hb : ∀ᶠ m in hyperfilter ℕ, i ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
    exact hb.and ((eventually_all_finset _).mpr fun t _ => ha t)
  choose d hd using hex
  refine ⟨d, fun i => (hd i).1, fun n q i j hi hj => ?_⟩
  have hmem (k : ℕ) (hk : max n q ≤ k) : (n, q) ∈ Finset.Iic (k, k) :=
    Finset.mem_Iic.mpr ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  exact ((hd i).2 _ (hmem i hi)).trans ((hd j).2 _ (hmem j hj)).symm

def unaryTuple {d : ℕ → ℕ} {n : ℕ} (p : Fin n → Model d) (x : Model d) :
    (Fin n ⊕ Unit) ⊕ Fin 0 → Model d :=
  Sum.elim (Sum.elim p (fun _ => x)) Fin.elim0

theorem localize_unary_here {d : ℕ → ℕ} {n i : ℕ} (p : Fin n → Model d)
    (x : Cube (d i)) (hp : ∀ l, (p l).1 ≠ i) :
    localize i ∘ unaryTuple p ⟨i, x⟩ = onePoint x := by
  funext l
  rcases l with (l | l) | l
  · exact localize_other (hp l)
  · exact localize_same i x
  · exact l.elim0

theorem localize_unary_away {d : ℕ → ℕ} {n i j : ℕ} (p : Fin n → Model d)
    (x : Cube (d j)) (hp : ∀ l, (p l).1 ≠ i) (hji : j ≠ i) :
    localize i ∘ unaryTuple p ⟨j, x⟩ = fun _ => none := by
  funext l
  rcases l with (l | l) | l
  · exact localize_other (hp l)
  · exact localize_other hji
  · exact l.elim0

theorem unary_compatible {d : ℕ → ℕ} {n q i j : ℕ} (p : Fin n → Model d)
    (x : Cube (d i)) (y : Cube (d j)) (hi : ∀ l, (p l).1 ≠ i) (hj : ∀ l, (p l).1 ≠ j)
    (hs : signature n q (d i) = signature n q (d j)) :
    Compatible (Equiv.swap i j) q (unaryTuple p ⟨i, x⟩) (unaryTuple p ⟨j, y⟩) := by
  intro k
  by_cases hki : k = i
  · subst k
    have he := congrArg (fun l => profile q (localize l ∘ unaryTuple p ⟨j, y⟩))
      (Equiv.swap_apply_left i j)
    refine (Eq.trans ?_ he.symm)
    rw [localize_unary_here p x hi, localize_unary_here p y hj, profile_onePoint q x, profile_onePoint q y]
    exact congrArg Prod.snd hs
  by_cases hkj : k = j
  · subst k
    have he := congrArg (fun l => profile q (localize l ∘ unaryTuple p ⟨j, y⟩))
      (Equiv.swap_apply_right i j)
    refine (Eq.trans ?_ he.symm)
    rw [localize_unary_away p x hj (Ne.symm hki), localize_unary_away p y hi hki]
    exact (congrArg Prod.fst hs).symm
  have he := congrArg (fun l => profile q (localize l ∘ unaryTuple p ⟨j, y⟩))
    (Equiv.swap_apply_of_ne_of_ne hki hkj)
  refine (Eq.trans ?_ he.symm)
  congr 1
  funext l
  rcases l with (l | l) | l
  · rfl
  · exact (localize_other (Ne.symm hki)).trans (localize_other (Ne.symm hkj)).symm
  · exact l.elim0

theorem finite_initial_blocks (d : ℕ → ℕ) (N : ℕ) :
    {x : Model d | x.1 < N}.Finite := by
  let f : ((i : Fin N) × Cube (d i)) → Model d := fun x => ⟨x.1, x.2⟩
  apply (Set.finite_range f).subset
  rintro ⟨i, x⟩ hi
  exact ⟨⟨⟨i, hi⟩, x⟩, rfl⟩

theorem model_minimal {d : ℕ → ℕ}
    (hd : ∀ n q, ∀ i j, max n q ≤ i → max n q ≤ j →
      signature n q (d i) = signature n q (d j)) :
    IsMinimal cubeLanguage (Model d) := by
  intro n φ p
  let B := Finset.univ.sup (fun l : Fin n => (p l).1)
  let N := max (B + 1) (max n (depth φ))
  let x₀ : Model d := ⟨N, fun _ => false⟩
  have hp (l : Fin n) : (p l).1 ≤ B := Finset.le_sup (f := fun l : Fin n => (p l).1) (Finset.mem_univ l)
  have hB : B < N := lt_of_lt_of_le (Nat.lt_succ_self B) (le_max_left _ _)
  have ha : max n (depth φ) ≤ N := le_max_right _ _
  have he (x : Model d) (hx : N ≤ x.1) :
      φ.Realize (Sum.elim p (fun _ => x)) ↔ φ.Realize (Sum.elim p (fun _ => x₀)) := by
    rcases x with ⟨i, x⟩
    apply realize_compatible (σ := Equiv.swap i N)
    exact unary_compatible p x (fun _ => false)
      (fun l => ne_of_lt ((hp l).trans_lt (hB.trans_le hx)))
      (fun l => ne_of_lt ((hp l).trans_lt hB))
      (hd n (depth φ) i N (ha.trans hx) ha)
  by_cases h₀ : φ.Realize (Sum.elim p (fun _ => x₀))
  · right
    apply (finite_initial_blocks d N).subset
    intro x hx
    exact lt_of_not_ge fun h => hx ((he x h).mpr h₀)
  · left
    apply (finite_initial_blocks d N).subset
    intro x hx
    exact lt_of_not_ge fun h => h₀ ((he x h).mp hx)

theorem modelRel_same {d : ℕ → ℕ} (k : ℕ) (a b c : Cube (d k)) :
    modelRel (⟨k, a⟩ : Model d) ⟨k, b⟩ ⟨k, c⟩ ↔ between a b c := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : k = j
    · subst j
      simpa only [localize_same, localRel] using hj
    · have hf : localize j (⟨k, a⟩ : Model d) = none := localize_other h
      rw [hf] at hj
      simp [localRel] at hj
  · intro h
    exact ⟨k, by simpa only [localize_same, localRel] using h⟩

theorem model_ip {d : ℕ → ℕ} (hd : ∀ k, k ≤ d k) : HasIP cubeLanguage (Model d) := by
  classical
  let r : cubeLanguage.Relations 3 := Relations.interval
  refine ⟨1, 2, r.formula ![.var (.inl 0), .var (.inr 0), .var (.inr 1)], ?_⟩
  intro k
  let e : Fin k → Fin (d k) := Fin.castLE (hd k)
  have he : Function.Injective e := Fin.castLE_injective _
  let a (i : Fin k) : Cube (d k) := fun l => decide (l = e i)
  let b (S : Set (Fin k)) : Cube (d k) := fun l => decide (∃ i, e i = l ∧ i ∈ S)
  refine ⟨fun i _ => ⟨k, a i⟩, fun S => ![⟨k, fun _ => false⟩, ⟨k, b S⟩], ?_⟩
  intro i S
  change modelRel (⟨k, a i⟩ : Model d) ⟨k, fun _ => false⟩ ⟨k, b S⟩ ↔ i ∈ S
  rw [modelRel_same]
  have hb : b S (e i) = true ↔ i ∈ S := by
    change decide (∃ j, e j = e i ∧ j ∈ S) = true ↔ _
    simp [he.eq_iff]
  constructor
  · intro h
    apply hb.mp
    have ha : a i (e i) = true := by simp [a]
    rcases h (e i) with hf | ht
    · rw [ha] at hf
      cases hf
    · exact ht.symm.trans ha
  · intro h l
    by_cases hl : l = e i
    · subst l
      exact Or.inr (by simp [a, hb.mpr h])
    · exact Or.inl (by simp [a, hl])

theorem model_infinite (d : ℕ → ℕ) : Infinite (Model d) :=
  Infinite.of_injective (fun k : ℕ => (⟨k, fun _ => false⟩ : Model d))
    (fun _ _ h => congrArg Sigma.fst h)

end OMA.MinimalCube

theorem OMA.solution : type_of% @OMA.S_mo_425043.main := by
  obtain ⟨d, hlarge, hstable⟩ := OMA.MinimalCube.select_dimensions
  exact ⟨OMA.MinimalCube.cubeLanguage, OMA.MinimalCube.Model d,
    OMA.MinimalCube.modelStructure d, OMA.MinimalCube.model_infinite d,
    OMA.MinimalCube.model_minimal hstable, OMA.MinimalCube.model_ip hlarge⟩
