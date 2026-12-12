import OMAStatements.S_mo_423525
namespace OMA.S_mo_423525

open Set Topology

abbrev RO := TopologicalSpace.Opens ℝ
abbrev Box (n : ℕ) := Fin n → RO
abbrev Code (R : Type*) := ∀ n, Box n → (Fin n → R) → Prop

variable {R : Type*}

def q0 (w : Code R) (p : R → ℝ) : Prop :=
  ∃ n U a, w n U a ∧ ∀ i, p (a i) ∈ U i

theorem q1 (w : Code R) : IsOpen {p | q0 w p} := by
  apply isOpen_iff_forall_mem_open.2
  rintro p ⟨n, U, a, hw, hp⟩
  refine ⟨⋂ i, (fun q : R → ℝ => q (a i)) ⁻¹' (U i : Set ℝ), ?_, ?_, ?_⟩
  · exact fun q hq => ⟨n, U, a, hw, mem_iInter.mp hq⟩
  · exact isOpen_iInter_of_finite fun i => (U i).isOpen.preimage (continuous_apply _)
  · exact mem_iInter.mpr hp

theorem q2 (s : Set (R → ℝ)) (hs : IsOpen s) :
    ∃ w : Code R, ∀ p, q0 w p ↔ p ∈ s := by
  classical
  refine ⟨fun _ U a => ∀ q : R → ℝ, (∀ i, q (a i) ∈ U i) → q ∈ s, ?_⟩
  intro p
  constructor
  · rintro ⟨n, U, a, h, hmem⟩
    exact h p hmem
  · intro hp
    obtain ⟨I, u, hi, hsub⟩ := isOpen_pi_iff.mp hs p hp
    let e := I.equivFin.symm
    refine ⟨I.card, fun j => ⟨u (e j), (hi _ (e j).property).1⟩,
      fun j => (e j).val, ?_, fun j => (hi _ (e j).property).2⟩
    intro q hq
    apply hsub
    intro i hI
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hI⟩
    have hmem : q (e j).val ∈ u (e j).val := hq j
    simpa only [hj] using hmem

def q3 (c : RO → Code R) (p : R → ℝ) (r : ℝ) : Prop :=
  ∀ U : RO, q0 (c U) p ↔ r ∈ U

def q4 [Ring R] (p : R → ℝ) : Prop :=
  p 0 = 0 ∧ p 1 = 1 ∧ (∀ a b, p (a+b) = p a + p b) ∧
    ∀ a b, p (a*b) = p a * p b

def Good [Ring R] (w : Code R) : Prop :=
  (∀ p, ¬ q0 w p → q4 p) ∧
  (∀ a b : R, (∀ p, ¬ q0 w p → p a = p b) → a = b) ∧
  (∀ c : RO → Code R, (∀ p, ¬ q0 w p → ∃ r, q3 c p r) →
    ∃ a : R, ∀ p, ¬ q0 w p → q3 c p (p a))

theorem q5 {S : Set (R → ℝ)} (c : RO → Code R) (f : S → ℝ)
    (h : ∀ p : S, q3 c p.val (f p)) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  let V : RO := ⟨U, hU⟩
  have heq : f ⁻¹' U = Subtype.val ⁻¹' {p | q0 (c V) p} :=
    Set.ext fun p => (h p V).symm
  rw [heq]
  exact (q1 _).preimage continuous_subtype_val

theorem q6 {S : Set (R → ℝ)} (f : ContinuousMap S ℝ) :
    ∃ c : RO → Code R, ∀ (p : S) (U : RO), q0 (c U) p.val ↔ f p ∈ U := by
  classical
  have hop (U : RO) := U.isOpen.preimage f.continuous
  have hambient (U : RO) := isOpen_induced_iff.mp (hop U)
  choose t ht he using hambient
  choose c hc using fun U => q2 (t U) (ht U)
  refine ⟨c, fun p U => (hc U p.val).trans ?_⟩
  exact Set.ext_iff.mp (he U) p

theorem q7 {c : RO → Code R} {p : R → ℝ} {r s : ℝ}
    (hr : q3 c p r) (hs : q3 c p s) : r = s := by
  by_contra h
  let U : RO := ⟨{s}ᶜ, isOpen_compl_singleton⟩
  have hmem : r ∈ U := h
  exact ((hs U).mp ((hr U).mpr hmem) : s ≠ s) rfl

theorem q8 [Ring R] (w : Code R) (hw : Good w) : Spatial R := by
  classical
  let S := {p : R → ℝ | ¬ q0 w p}
  let coord (a : R) : ContinuousMap S ℝ :=
    ⟨fun p => p.val a, (continuous_apply a).comp continuous_subtype_val⟩
  let E : R →+* ContinuousMap S ℝ :=
    { toFun := coord
      map_zero' := ContinuousMap.ext fun p => (hw.1 p.val p.property).1
      map_one' := ContinuousMap.ext fun p => (hw.1 p.val p.property).2.1
      map_add' := fun a b => ContinuousMap.ext fun p => (hw.1 p.val p.property).2.2.1 a b
      map_mul' := fun a b => ContinuousMap.ext fun p => (hw.1 p.val p.property).2.2.2 a b }
  refine ⟨S, inferInstance, ⟨RingEquiv.ofBijective E ⟨?_, ?_⟩⟩⟩
  · intro a b h
    exact hw.2.1 a b fun p hp => DFunLike.congr_fun h (⟨p, hp⟩ : S)
  · intro f
    obtain ⟨c, hc⟩ := q6 f
    obtain ⟨a, ha⟩ := hw.2.2 c fun p hp => ⟨f ⟨p, hp⟩, hc ⟨p, hp⟩⟩
    exact ⟨a, ContinuousMap.ext fun p => q7 (ha p.val p.property) (hc p)⟩

theorem q9 [Ring R] {X : Type*} [TopologicalSpace X]
    (e : R ≃+* ContinuousMap X ℝ) : ∃ w : Code R, Good w := by
  classical
  let d (x : X) (a : R) : ℝ := e a x
  have hd : Continuous d := continuous_pi fun a => (e a).continuous
  let S := closure (range d)
  obtain ⟨w, hw⟩ := q2 Sᶜ isClosed_closure.isOpen_compl
  have hS (p : R → ℝ) : ¬ q0 w p ↔ p ∈ S := by
    simp only [hw, mem_compl_iff, not_not]
  have hx (x : X) : d x ∈ S := subset_closure (mem_range_self x)
  let j (x : X) : S := ⟨d x, hx x⟩
  have hj : Continuous j := hd.subtype_mk _
  have hdense : DenseRange j := by
    intro p
    rw [closure_subtype]
    change p.val ∈ closure (Subtype.val '' range j)
    rw [← range_comp, show Subtype.val ∘ j = d from rfl]
    exact p.property
  have extS {f g : S → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ x, f (j x) = g (j x)) : f = g :=
    hdense.equalizer hf hg (funext h)
  let ev (a : R) (p : S) := p.val a
  have hev (a : R) : Continuous (ev a) := (continuous_apply a).comp continuous_subtype_val
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p hp
    let y : S := ⟨p, (hS p).mp hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (extS (hev 0) (g := fun _ => 0) continuous_const
        (fun x => by change e 0 x = 0; simp)) y
    · exact congrFun (extS (hev 1) (g := fun _ => 1) continuous_const
        (fun x => by change e 1 x = 1; simp)) y
    · intro a b
      exact congrFun (extS (hev (a + b)) ((hev a).add (hev b))
        (fun x => by change e (a + b) x = e a x + e b x; simp)) y
    · intro a b
      exact congrFun (extS (hev (a * b)) ((hev a).mul (hev b))
        (fun x => by change e (a * b) x = e a x * e b x; simp)) y
  · intro a b hab
    exact e.injective (ContinuousMap.ext fun x => hab (d x) ((hS _).mpr (hx x)))
  · intro c h
    choose f hf using fun y : S => h y.val ((hS _).mpr y.property)
    have hcont := q5 c f hf
    let g : ContinuousMap X ℝ := ⟨f ∘ j, hcont.comp hj⟩
    obtain ⟨a, ha⟩ := e.surjective g
    have hfg : ev a = f := extS (hev a) hcont fun x => DFunLike.congr_fun ha x
    refine ⟨a, fun p hp => ?_⟩
    let y : S := ⟨p, (hS p).mp hp⟩
    change q3 c p (ev a y)
    rw [congrFun hfg y]
    exact hf y

abbrev qa (P : ℕ → Type) (R : Type*) := ∀ n, P n → (Fin n → R) → Prop
abbrev qb (P : ℕ → Type) := ∀ n, Box n → P n
abbrev qc (P : ℕ → Type) := ℝ → P 1

variable {V : Type} {P : ℕ → Type} [Ring R]

def qd (ρ : qa P R) (w : qb P) : Code R :=
  fun n U => ρ n (w n U)

def Reads (ρ : qa P R) (z : qc P) (p : R → ℝ) : Prop :=
  ∀ a r, ρ 1 (z r) (fun _ => a) ↔ p a = r

def qe (z : qc P) (a : Term V) (r : ℝ) : Formula V P :=
  .rel (z r) fun _ => a

theorem qf {ρ : qa P R} {z : qc P} {p : R → ℝ}
    (h : Reads ρ z p) (x : V → R) (a : Term V) (r : ℝ) :
    (qe z a r).Realize x ρ ↔ p (a.eval x) = r := h _ _

def qg (b : Prop) : Formula V P :=
  .anyOf fun _ : PLift b => .allOf fun i : Empty => i.elim

theorem qh (b : Prop) (x : V → R) (ρ : qa P R) :
    (qg b).Realize x ρ ↔ b := by
  simp [qg, Formula.Realize]

def qi (z : qc P) : Formula V P :=
  .allV Unit (.anyOf fun r : ℝ => .allOf fun s : ℝ =>
    .iff' (qe z (.var (.inl ())) s) (qg (r = s)))

theorem qj (z : qc P) (x : V → R) (ρ : qa P R) :
    (qi z).Realize x ρ ↔ ∃ p, Reads ρ z p := by
  classical
  change (∀ a : Unit → R, ∃ r : ℝ, ∀ s : ℝ,
    (ρ 1 (z s) (fun _ => a ()) ↔ (qg (r = s)).Realize (Sum.elim a x) ρ)) ↔ _
  simp only [qh]
  constructor
  · intro h
    choose f hf using fun a : R => h (fun _ => a)
    exact ⟨f, hf⟩
  · rintro ⟨p, h⟩ a
    exact ⟨p (a ()), h _⟩

def qk (w : qb P) (z : qc P) : Formula V P :=
  .anyOf fun n : ℕ => .anyOf fun U : Box n => .exV (Fin n)
    (.conj (.rel (w n U) fun i => .var (.inl i))
      (.allOf fun i : Fin n => .anyOf fun r : (U i : Set ℝ) =>
        qe z (.var (.inl i)) r.val))

theorem ql {p : R → ℝ} (w : qb P) {z : qc P} (x : V → R)
    {ρ : qa P R} (h : Reads ρ z p) :
    (qk w z).Realize x ρ ↔ q0 (qd ρ w) p := by
  change (∃ (n : ℕ) (U : Box n) (a : Fin n → R), ρ n (w n U) a ∧
    ∀ i, ∃ r : (U i : Set ℝ), ρ 1 (z r.val) (fun _ => a i)) ↔ _
  unfold Reads at h
  simp [h, q0, qd]

abbrev qm (P : ℕ → Type) := fun n => ℝ ⊕ P n

def qn (w : qb P) (body : Formula V (qm P)) : Formula V P :=
  .allR (fun _ => ℝ) <| .imp (qi Sum.inl) <| .imp
    (.neg (qk (fun n U => Sum.inr (w n U)) Sum.inl)) body

def qo {I : ℕ → Type} (q : qa I R) (ρ : qa P R) :
    qa (fun n => I n ⊕ P n) R := fun n => Sum.elim (q n) (ρ n)

theorem qp (w : qb P) (body : Formula V (qm P))
    (x : V → R) (ρ : qa P R) (A : (R → ℝ) → Prop)
    (hb : ∀ (q : qa (fun _ => ℝ) R) (p : R → ℝ),
      Reads (qo q ρ) Sum.inl p → (body.Realize x (qo q ρ) ↔ A p)) :
    (qn w body).Realize x ρ ↔ ∀ p, ¬ q0 (qd ρ w) p → A p := by
  change (∀ q : qa (fun _ => ℝ) R,
    (qi Sum.inl).Realize x (qo q ρ) →
    ¬ (qk (fun n U => Sum.inr (w n U)) Sum.inl).Realize x (qo q ρ) →
    body.Realize x (qo q ρ)) ↔ _
  constructor
  · intro h p hp
    let q : qa (fun _ => ℝ) R := fun n r a =>
      ∀ i : Fin n, p (a i) = r
    have hr : Reads (qo q ρ) Sum.inl p := by
      intro a r
      change (∀ _ : Fin 1, p a = r) ↔ p a = r
      simp
    apply (hb q p hr).mp
    apply h q ((qj _ _ _).mpr ⟨p, hr⟩)
    exact fun hi => hp ((ql _ _ hr).mp hi)
  · intro h q hok hn
    obtain ⟨p, hr⟩ := (qj _ _ _).mp hok
    apply (hb q p hr).mpr
    exact h p fun hi => hn ((ql _ _ hr).mpr hi)

def qq (c : RO → qb P) (z : qc P) (r : ℝ) : Formula V P :=
  .allOf fun U : RO => .iff' (qk (c U) z) (qg (r ∈ U))

theorem qr (c : RO → qb P) {z : qc P} {p : R → ℝ} (r : ℝ)
    (x : V → R) {ρ : qa P R} (h : Reads ρ z p) :
    (qq c z r).Realize x ρ ↔ q3 (fun U => qd ρ (c U)) p r := by
  change (∀ U : RO, (qk (c U) z).Realize x ρ ↔ (qg (r ∈ U)).Realize x ρ) ↔ _
  simp only [ql _ _ h, qh, q3]

def qs (z : qc P) (a b : Term V) : Formula V P :=
  .anyOf fun r : ℝ => .conj (qe z a r) (qe z b r)

theorem qt {z : qc P} {p : R → ℝ} (a b : Term V) (x : V → R)
    {ρ : qa P R} (h : Reads ρ z p) :
    (qs z a b).Realize x ρ ↔ p (a.eval x) = p (b.eval x) := by
  change (∃ r, (qe z a r).Realize x ρ ∧ (qe z b r).Realize x ρ) ↔ _
  simp [qf h, eq_comm]

omit [Ring R] in
theorem qu {A : R → R → Prop} :
    (∀ q : Bool → R, A (q false) (q true)) ↔ ∀ a b, A a b := by
  exact ⟨fun h a b => h (Bool.rec a b), fun h q => h _ _⟩

def qv (z : qc P)
    (t : Term (Bool ⊕ V) → Term (Bool ⊕ V) → Term (Bool ⊕ V)) (op : ℝ → ℝ → ℝ) :
    Formula V P :=
  let a : Term (Bool ⊕ V) := .var (.inl false)
  let b : Term (Bool ⊕ V) := .var (.inl true)
  .allV Bool (.allOf fun r : ℝ => .allOf fun s : ℝ =>
    .imp (qe z a r) (.imp (qe z b s) (qe z (t a b) (op r s))))

def homF (z : qc P) : Formula V P :=
  .conj (qe z .zero 0) <| .conj (qe z .one 1) <| .conj
    (qv z Term.add (· + ·)) (qv z Term.mul (· * ·))

theorem qw {z : qc P} {p : R → ℝ} (x : V → R) {ρ : qa P R}
    (h : Reads ρ z p) (t : Term (Bool ⊕ V) → Term (Bool ⊕ V) → Term (Bool ⊕ V))
    (op : ℝ → ℝ → ℝ) (opR : R → R → R)
    (ht : ∀ y a b, (t a b).eval y = opR (a.eval y) (b.eval y)) :
    (qv z t op).Realize x ρ ↔ ∀ a b, p (opR a b) = op (p a) (p b) := by
  change (∀ (q : Bool → R) (r s : ℝ),
    (qe z (.var (.inl false)) r).Realize (Sum.elim q x) ρ →
    (qe z (.var (.inl true)) s).Realize (Sum.elim q x) ρ →
    (qe z (t (.var (.inl false)) (.var (.inl true))) (op r s)).Realize (Sum.elim q x) ρ) ↔ _
  simp only [qf h, ht, Term.eval, Sum.elim_inl]
  simpa using (qu (A := fun a b => p (opR a b) = op (p a) (p b)))

theorem qx {z : qc P} {p : R → ℝ} (x : V → R) {ρ : qa P R}
    (h : Reads ρ z p) : (homF z).Realize x ρ ↔ q4 p := by
  change ((qe z .zero 0).Realize x ρ ∧ (qe z .one 1).Realize x ρ ∧
    (qv z Term.add (· + ·)).Realize x ρ ∧ (qv z Term.mul (· * ·)).Realize x ρ) ↔ _
  rw [qw x h _ _ (· + ·) (fun _ _ _ => rfl),
      qw x h _ _ (· * ·) (fun _ _ _ => rfl),
      qf h, qf h]
  rfl

def qy (w : qb P) : Formula V P :=
  let a : Term (Bool ⊕ V) := .var (.inl false)
  let b : Term (Bool ⊕ V) := .var (.inl true)
  .allV Bool (.imp (qn w (qs Sum.inl a b)) (.equal a b))

theorem qz (w : qb P) (x : V → R) (ρ : qa P R) :
    (qy w).Realize x ρ ↔
    ∀ a b : R, (∀ p, ¬ q0 (qd ρ w) p → p a = p b) → a = b := by
  rw [← qu]
  apply forall_congr'
  intro q
  change ((qn w (qs Sum.inl (.var (.inl false)) (.var (.inl true)))).Realize
      (Sum.elim q x) ρ → q false = q true) ↔ _
  rw [qp _ _ _ _ (fun p => p (q false) = p (q true))
    (fun _ _ h => qt _ _ _ h)]

abbrev qA (P : ℕ → Type) := fun n => (RO × Box n) ⊕ P n

def qB (w : qb P) : qb (qA P) :=
  fun n U => .inr (w n U)

def qC (U : RO) : qb (qm (qA P)) :=
  fun _ B => .inr (.inl (U, B))

def qD (w : qb P) : Formula V (qA P) :=
  qn (qB w) (.anyOf fun r : ℝ => qq qC Sum.inl r)

def qE (w : qb P) : Formula V (qA P) :=
  .exV Unit <| qn (qB w) <| .allOf fun r : ℝ =>
    .imp (qe Sum.inl (.var (.inl ())) r) (qq qC Sum.inl r)

def qF (k : qa (fun n => RO × Box n) R) (U : RO) : Code R :=
  fun n B => k n (U, B)

theorem qG (w : qb P) (x : V → R) (ρ : qa P R)
    (k : qa (fun n => RO × Box n) R) :
    (qD w).Realize x (qo k ρ) ↔ ∀ p, ¬ q0 (qd ρ w) p →
      ∃ r, q3 (qF k) p r := by
  apply qp
  intro q p h
  apply exists_congr
  intro r
  exact qr _ r x h

theorem qH (w : qb P) (x : V → R) (ρ : qa P R)
    (k : qa (fun n => RO × Box n) R) :
    (qE w).Realize x (qo k ρ) ↔
      ∃ a : R, ∀ p, ¬ q0 (qd ρ w) p → q3 (qF k) p (p a) := by
  let F : Formula (Unit ⊕ V) (qm (qA P)) := .allOf fun r : ℝ =>
    .imp (qe Sum.inl (.var (.inl ())) r) (qq qC Sum.inl r)
  have hh (a : Unit → R) : (qn (qB w) F).Realize (Sum.elim a x) (qo k ρ) ↔
      ∀ p, ¬ q0 (qd ρ w) p → q3 (qF k) p (p (a ())) := by
    apply qp
    intro q p h
    change (∀ r, (qe Sum.inl (.var (.inl ())) r).Realize (Sum.elim a x) (qo q (qo k ρ)) →
      (qq qC Sum.inl r).Realize (Sum.elim a x) (qo q (qo k ρ))) ↔ _
    simp only [qf h, qr _ _ _ h, Term.eval, Sum.elim_inl]
    exact ⟨fun hr => hr _ rfl, fun hr _ he => he ▸ hr⟩
  change (∃ a : Unit → R, (qn (qB w) F).Realize (Sum.elim a x) _) ↔ _
  simp only [hh]
  exact ⟨fun ⟨a, h⟩ => ⟨a (), h⟩, fun ⟨a, h⟩ => ⟨fun _ => a, h⟩⟩

def qI (w : qb P) : Formula V P :=
  .allR (fun n => RO × Box n) (.imp (qD w) (qE w))

theorem qJ (w : qb P) (x : V → R) (ρ : qa P R) :
    (qI w).Realize x ρ ↔
    ∀ c : RO → Code R, (∀ p, ¬ q0 (qd ρ w) p → ∃ r, q3 c p r) →
      ∃ a : R, ∀ p, ¬ q0 (qd ρ w) p → q3 c p (p a) := by
  change (∀ k, (qD w).Realize x (qo k ρ) →
    (qE w).Realize x (qo k ρ)) ↔ _
  simp only [qG, qH]
  exact ⟨fun h c => h (fun n v => c v.1 n v.2), fun h k => h (qF k)⟩

def goodF (w : qb P) : Formula V P :=
  .conj (qn w (homF Sum.inl)) (.conj (qy w) (qI w))

theorem qK (w : qb P) (x : V → R) (ρ : qa P R) :
    (goodF w).Realize x ρ ↔ Good (qd ρ w) := by
  change ((qn w (homF Sum.inl)).Realize x ρ ∧
    (qy w).Realize x ρ ∧ (qI w).Realize x ρ) ↔ _
  rw [qp _ _ _ _ q4 (fun _ _ h => qx x h),
    qz, qJ]
  rfl

def spatialSentence : Sentence := .exR Box (goodF fun _ U => .inl U)

theorem spatialSentence_spec (R : Type*) [Ring R] :
    spatialSentence.Holds R ↔ Spatial R := by
  change (∃ w : Code R, (goodF (fun _ U => Sum.inl U)).Realize
    (Empty.elim : Empty → R) (qo w (fun _ => Empty.elim))) ↔ _
  simp only [qK]
  constructor
  · rintro ⟨w, hw⟩
    exact q8 w hw
  · rintro ⟨X, t, ⟨e⟩⟩
    exact q9 e

end OMA.S_mo_423525

theorem OMA.solution : type_of% @OMA.S_mo_423525.main :=
  ⟨OMA.S_mo_423525.spatialSentence, OMA.S_mo_423525.spatialSentence_spec⟩
