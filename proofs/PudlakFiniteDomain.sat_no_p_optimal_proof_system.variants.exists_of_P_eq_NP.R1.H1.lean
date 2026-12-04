import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Computability.TuringMachine.Computable

/-! A polynomial-time decider yields a polynomial-time retraction onto its language. -/

open Turing Computability ComplexityTheory

namespace OMA.Retract

def q1 {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma q1.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) : q1 f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma q1.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : q1 f a (some b) m₁) (h₂ : q1 f b c m₂) : q1 f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma q1.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : q1 f a b m) (hm : m ≤ m') : q1 f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

inductive Slot
  | inp
  | save
  | rev
  | out
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{Slot.inp, Slot.save, Slot.rev, Slot.out}, by intro x; cases x <;> simp⟩

inductive Ph
  | dup
  | toM
  | read
  | emit
  | wipe
  | write
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.dup, Ph.toM, Ph.read, Ph.emit, Ph.wipe, Ph.write}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

abbrev G : Slot ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def q2 : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (q2 q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (q2 q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (q2 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (q2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (q2 q₁) (q2 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr Ph.read)

def q3 : List Bool → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | [] => .load (fun _ => (M.initialState, none)) .halt
  | b :: bs => .push (Sum.inl Slot.out) (fun _ => b) (q3 bs)

variable (const : List Bool)

def q4 : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | Sum.inl l => q2 M (M.m l)
  | Sum.inr .dup =>
    .pop (Sum.inl Slot.inp) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl Slot.save) (fun v => v.2.getD false) <|
          .push (Sum.inl Slot.rev) (fun v => v.2.getD false) <|
            .goto fun _ => Sum.inr Ph.dup)
        (.goto fun _ => Sum.inr Ph.toM)
  | Sum.inr .toM =>
    .pop (Sum.inl Slot.rev) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr Ph.toM)
        (.load (fun _ => (M.initialState, none)) <|
          .goto fun _ => Sum.inl M.main)
  | Sum.inr .read =>
    .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eOut)) <|
      .branch (fun v => v.2.getD false)
        (.goto fun _ => Sum.inr Ph.emit)
        (.goto fun _ => Sum.inr Ph.wipe)
  | Sum.inr .emit =>
    .pop (Sum.inl Slot.save) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl Slot.out) (fun v => v.2.getD false) <|
          .goto fun _ => Sum.inr Ph.emit)
        (.load (fun _ => (M.initialState, none)) .halt)
  | Sum.inr .wipe =>
    .pop (Sum.inl Slot.save) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.goto fun _ => Sum.inr Ph.wipe)
        (.goto fun _ => Sum.inr Ph.write)
  | Sum.inr .write => q3 M const.reverse

def N : FinTM2 :=
  letI := M.kFin
  letI := M.kDecidableEq
  letI := M.ΛFin
  letI := M.σFin
  { K := Slot ⊕ M.K
    k₀ := Sum.inl Slot.inp
    k₁ := Sum.inl Slot.out
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr Ph.dup
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := q4 M e eOut const }

variable {M e eOut const}

def mk (inp save rev out : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Slot ⊕ M.K, List (G M k)
  | Sum.inl .inp => inp
  | Sum.inl .save => save
  | Sum.inl .rev => rev
  | Sum.inl .out => out
  | Sum.inr k => S k

lemma q5 (i i' save rev out : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk i save rev out S) (Sum.inl Slot.inp) i' = mk i' save rev out S := by
  funext k
  cases k with
  | inl s => cases s <;> simp [Function.update, mk]
  | inr k => simp [Function.update, mk]

lemma q6 (i save save' rev out : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk i save rev out S) (Sum.inl Slot.save) save' = mk i save' rev out S := by
  funext k
  cases k with
  | inl s => cases s <;> simp [Function.update, mk]
  | inr k => simp [Function.update, mk]

lemma q7 (i save rev rev' out : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk i save rev out S) (Sum.inl Slot.rev) rev' = mk i save rev' out S := by
  funext k
  cases k with
  | inl s => cases s <;> simp [Function.update, mk]
  | inr k => simp [Function.update, mk]

lemma q8 (i save rev out out' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk i save rev out S) (Sum.inl Slot.out) out' = mk i save rev out' S := by
  funext k
  cases k with
  | inl s => cases s <;> simp [Function.update, mk]
  | inr k => simp [Function.update, mk]

lemma q9 (i save rev out : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (G M (Sum.inr k))) :
    Function.update (mk i save rev out S) (Sum.inr k) v = mk i save rev out (Function.update S k v) := by
  funext k'
  cases k' with
  | inl s => cases s <;> rfl
  | inr k' =>
    by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]

def cfg (l : Ph) (v : M.σ × Option Bool) (inp save rev out : List Bool)
    (S : ∀ k, List (M.Γ k)) : (N M e eOut const).Cfg :=
  ⟨some (Sum.inr l), v, mk inp save rev out S⟩

def embed (c : TM2.Cfg M.Γ M.Λ M.σ) (save : List Bool) : (N M e eOut const).Cfg :=
  ⟨match c.l with
    | some l => some (Sum.inl l)
    | none => some (Sum.inr Ph.read),
   (c.var, none), mk [] save [] [] c.stk⟩

lemma q10 (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (save : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (q2 M q) (v, none) (mk [] save [] [] S) =
      embed (e := e) (eOut := eOut) (const := const) (TM2.stepAux q v S) save := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [q2, TM2.stepAux]
    rw [q9]
    exact ih _ _
  | peek k f q ih =>
    simp only [q2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [q2, TM2.stepAux]
    rw [q9]
    exact ih _ _
  | load a q ih =>
    simp only [q2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ z3 z4 =>
    simp only [q2, TM2.stepAux, z3, z4]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma q11 (c : TM2.Cfg M.Γ M.Λ M.σ) (save : List Bool) (hl : c.l.isSome) :
    (N M e eOut const).step (embed c save) =
      (M.step c).map (fun c' => embed c' save) := by
  rcases c with ⟨_ | l, v, S⟩
  · simp at hl
  · change some (TM2.stepAux (q2 M (M.m l)) (v, none) (mk [] save [] [] S)) = _
    rw [q10]
    rfl

lemma q12 (n : ℕ) (c : TM2.Cfg M.Γ M.Λ M.σ) (save : List Bool)
    (h : ∀ k < n, ((flip bind M.step)^[k] (some c)).elim False (fun c' => c'.l.isSome)) :
    (flip bind (N M e eOut const).step)^[n] (some (embed c save)) =
      ((flip bind M.step)^[n] (some c)).map (fun c' => embed c' save) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih c (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]
    cases hM : (flip bind M.step)^[n] (some c) with
    | none => rfl
    | some c' =>
      have hl : c'.l.isSome := by
        have hk := h n (Nat.lt_succ_self n)
        rwa [hM] at hk
      exact q11 c' save hl

lemma q13 {σ : Type} (f : σ → Option σ) (m : ℕ) : (flip bind f)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma q14 {σ : Type} {f : σ → Option σ} {o : Option σ} {b : σ} {m n : ℕ}
    (h : (flip bind f)^[n] o = some b) (hm : m ≤ n) : ((flip bind f)^[m] o).isSome := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hm
  rw [Nat.add_comm, Function.iterate_add_apply] at h
  cases hp : (flip bind f)^[m] o with
  | none => rw [hp, q13] at h; simp at h
  | some _ => simp

lemma q15 {n k : ℕ} {a b : M.Cfg}
    (h : (flip bind M.step)^[n] (some a) = some b) (_hb : b.l = none) (hk : k < n) :
    ((flip bind M.step)^[k] (some a)).elim False (fun c => c.l.isSome) := by
  have hs := q14 h (Nat.succ_le_of_lt hk)
  rw [Function.iterate_succ_apply'] at hs
  cases hc : (flip bind M.step)^[k] (some a) with
  | none =>
    rw [hc] at hs
    simp [flip, Option.bind] at hs
  | some c =>
    simp only [Option.elim]
    rcases c with ⟨l, v, S⟩
    cases l with
    | some _ => simp
    | none =>
      exfalso
      rw [hc] at hs
      simp [TM2.step] at hs
      cases hs

lemma q16 (v : M.σ) (o : Option Bool) (b : Bool) (rest save rev : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .dup (v, o) (b :: rest) save rev [] S) =
      some (cfg .dup (v, some b) rest (b :: save) (b :: rev) [] S) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .dup)) (v, o)
    (mk (b :: rest) save rev [] S)) = _
  simp [q4, TM2.stepAux, mk, q5, q6, q7, cfg]; rfl

lemma q17 (v : M.σ) (o : Option Bool) (save rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .dup (v, o) [] save rev [] S) =
      some (cfg .toM (v, none) [] save rev [] S) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .dup)) (v, o) (mk [] save rev [] S)) = _
  simp [q4, TM2.stepAux, mk, q5, cfg]; rfl

lemma q18 (v : M.σ) (o : Option Bool) (s save rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    q1 (N M e eOut const).step (cfg .dup (v, o) s save rev [] S)
      (some (cfg .toM (v, none) [] (s.reverse ++ save) (s.reverse ++ rev) [] S))
      (s.length + 1) := by
  induction s generalizing o save rev with
  | nil =>
    simpa using q1.single (q17 (M := M) (e := e) (eOut := eOut) (const := const) v o save rev S)
  | cons b s ih =>
    have h1 := q1.single (q16 (M := M) (e := e) (eOut := eOut) (const := const)
      v o b s save rev S)
    have h2 := ih (some b) (b :: save) (b :: rev)
    have := q1.trans h1 h2
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma q19 (v : M.σ) (o : Option Bool) (c : Bool) (a save : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .toM (v, o) [] save (c :: a) [] S) =
      some (cfg .toM (v, some c) [] save a []
        (Function.update S M.k₀ (e.symm c :: S M.k₀))) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .toM)) (v, o)
    (mk [] save (c :: a) [] S)) = _
  simp [q4, TM2.stepAux, mk, q7, q9, cfg]; rfl

lemma q20 (v : M.σ) (o : Option Bool) (save : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .toM (v, o) [] save [] [] S) =
      some (embed (e := e) (eOut := eOut) (const := const)
        ⟨some M.main, M.initialState, S⟩ save) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .toM)) (v, o) (mk [] save [] [] S)) = _
  simp [q4, TM2.stepAux, mk, q7, cfg, embed]; rfl

lemma q21 (v : M.σ) (o : Option Bool) (a save : List Bool) (S : ∀ k, List (M.Γ k)) :
    q1 (N M e eOut const).step (cfg .toM (v, o) [] save a [] S)
      (some (embed (e := e) (eOut := eOut) (const := const)
        ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩ save))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact q1.single (q20 (M := M) (e := e) (eOut := eOut) (const := const) v o save S)
  | cons c a ih =>
    have h1 := q1.single (q19 (M := M) (e := e) (eOut := eOut) (const := const)
      v o c a save S)
    have h2 := ih (some c) (Function.update S M.k₀ (e.symm c :: S M.k₀))
    have := q1.trans h1 h2
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.map_cons, List.append_assoc, Nat.add_comm] using this

lemma q22 (v : M.σ) (bit : M.Γ M.k₁) (save : List Bool) :
    (N M e eOut const).step
        (cfg .read (v, none) [] save [] [] (Function.update (fun _ => []) M.k₁ [bit])) =
      some (cfg (if eOut bit then Ph.emit else Ph.wipe) (v, some (eOut bit)) [] save [] []
        (fun _ => [])) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .read)) (v, none)
    (mk [] save [] [] (Function.update (fun _ => []) M.k₁ [bit]))) = _
  cases hbit : eOut bit with
  | false =>
    simp [q4, TM2.stepAux, mk, q9, cfg, hbit, List.tail]
    congr 1
  | true =>
    simp [q4, TM2.stepAux, mk, q9, cfg, hbit, List.tail]
    congr 1

lemma q23 (v : M.σ) (o : Option Bool) (b : Bool) (rest out : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .emit (v, o) [] (b :: rest) [] out S) =
      some (cfg .emit (v, some b) [] rest [] (b :: out) S) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .emit)) (v, o)
    (mk [] (b :: rest) [] out S)) = _
  simp [q4, TM2.stepAux, mk, q6, q8, cfg]; rfl

lemma q24 (v : M.σ) (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .emit (v, o) [] [] [] out S) =
      some ⟨none, (M.initialState, none), mk [] [] [] out S⟩ := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .emit)) (v, o) (mk [] [] [] out S)) = _
  simp [q4, TM2.stepAux, mk, q6]; rfl

lemma q25 (v : M.σ) (o : Option Bool) (a out : List Bool) (S : ∀ k, List (M.Γ k)) :
    q1 (N M e eOut const).step (cfg .emit (v, o) [] a [] out S)
      (some ⟨none, (M.initialState, none), mk [] [] [] (a.reverse ++ out) S⟩)
      (a.length + 1) := by
  induction a generalizing o out with
  | nil =>
    simpa using q1.single (q24 (M := M) (e := e) (eOut := eOut) (const := const) v o out S)
  | cons b a ih =>
    have h1 := q1.single (q23 (M := M) (e := e) (eOut := eOut) (const := const)
      v o b a out S)
    have h2 := ih (some b) (b :: out)
    have := q1.trans h1 h2
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma q26 (v : M.σ) (o : Option Bool) (b : Bool) (rest : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .wipe (v, o) [] (b :: rest) [] [] S) =
      some (cfg .wipe (v, some b) [] rest [] [] S) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .wipe)) (v, o)
    (mk [] (b :: rest) [] [] S)) = _
  simp [q4, TM2.stepAux, mk, q6, cfg]; rfl

lemma q27 (v : M.σ) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .wipe (v, o) [] [] [] [] S) =
      some (cfg .write (v, none) [] [] [] [] S) := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .wipe)) (v, o) (mk [] [] [] [] S)) = _
  simp [q4, TM2.stepAux, mk, q6, cfg]; rfl

lemma q28 (v : M.σ) (o : Option Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    q1 (N M e eOut const).step (cfg .wipe (v, o) [] a [] [] S)
      (some (cfg .write (v, none) [] [] [] [] S)) (a.length + 1) := by
  induction a generalizing o with
  | nil =>
    exact q1.single (q27 (M := M) (e := e) (eOut := eOut) (const := const) v o S)
  | cons b a ih =>
    have := q1.trans (q1.single (q26 (M := M) (e := e) (eOut := eOut) (const := const)
      v o b a S)) (ih (some b))
    simpa [Nat.add_comm] using this

lemma q29 (bits acc : List Bool) (v : M.σ × Option Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (q3 M bits) v (mk [] [] [] acc S) =
      ⟨none, (M.initialState, none), mk [] [] [] (bits.reverse ++ acc) S⟩ := by
  induction bits generalizing acc with
  | nil => simp [q3, TM2.stepAux, mk]
  | cons b bs ih =>
    simp only [q3, TM2.stepAux, mk]
    rw [q8]
    have z0 := ih (b :: acc)
    simp only [List.reverse_cons, List.append_assoc] at z0 ⊢
    exact z0

lemma q30 (v : M.σ × Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e eOut const).step (cfg .write v [] [] [] [] S) =
      some ⟨none, (M.initialState, none), mk [] [] [] const S⟩ := by
  show some (TM2.stepAux (q4 M e eOut const (Sum.inr .write)) v (mk [] [] [] [] S)) = _
  simp only [q4]
  rw [q29]
  simp [List.reverse_reverse]; rfl

lemma q31 (l : List Bool) :
    initList (N M e eOut const) l =
      cfg .dup (M.initialState, none) l [] [] [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k with
  | inl s => cases s <;> rfl
  | inr k => rfl

lemma q32 (s : List Bool) :
    haltList (N M e eOut const) s =
      ⟨none, (M.initialState, none), mk [] [] [] s (fun _ => [])⟩ := by
  simp only [haltList, N]
  congr 1
  funext k
  cases k with
  | inl s' =>
    cases s' with
    | inp => simp [mk, dif_neg]
    | save => simp [mk, dif_neg]
    | rev => simp [mk, dif_neg]
    | out => with_unfolding_all rfl
  | inr k => simp [mk, dif_neg]

lemma q33 (s : List (M.Γ M.k₀)) (save : List Bool) :
    embed (e := e) (eOut := eOut) (const := const) (initList M s) save =
      embed ⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ save := by
  simp only [initList, embed]
  congr 1
  funext k
  cases k with
  | inl z2 => cases z2 <;> rfl
  | inr k =>
    by_cases h : k = M.k₀
    · subst h
      simp [mk]
    · simp [mk, Function.update_of_ne h, h]

lemma q34 {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ} (save : List Bool)
    (h : TM2OutputsInTime M s (some out) T) :
    q1 (N M e eOut const).step
      (embed (e := e) (eOut := eOut) (const := const) (initList M s) save)
      (some (embed (haltList M out) save)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have z1 : ∀ k < n, ((flip bind M.step)^[k] (some (initList M s))).elim False
      (fun c => c.l.isSome) :=
    fun k hk => q15 (M := M) hn (by simp [haltList]) hk
  have := q12 (e := e) (eOut := eOut) (const := const) n (initList M s) save z1
  rw [this, hn]
  rfl

end OMA.Retract

open OMA.Retract

theorem OMA.solution :
    OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H1 := by
  intro L z1 hL
  obtain ⟨M⟩ := hL
  let z2 := N M.tm M.inputAlphabet M.outputAlphabet (BitstringEncoding.bitEncode z1)
  refine ⟨{ tm := z2
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := M.time + 3 * Polynomial.X + 5
            outputsFun := fun w => ?_ }⟩
  let z0 := BitstringEncoding.bitEncode (α := List Bool) w
  have z10 : M.time.eval z0.length + 3 * z0.length + 5 ≤
      (M.time + 3 * Polynomial.X + 5).eval z0.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  have z15 : List.map M.outputAlphabet.invFun (BitstringEncoding.bitEncode (L w)) =
      [M.outputAlphabet.symm (L w)] := by
    simp [BitstringEncoding.bitEncode]
    rfl
  have z22 : q1 z2.step (initList z2 z0)
      (some (haltList z2 (if L w then z0 else BitstringEncoding.bitEncode z1)))
      (M.time.eval z0.length + 3 * z0.length + 5) := by
    rw [q31]
    have z7 := q18 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
      (const := BitstringEncoding.bitEncode z1) M.tm.initialState none z0 [] [] (fun _ => [])
    simp only [List.append_nil] at z7
    have z9 := q21 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
      (const := BitstringEncoding.bitEncode z1) M.tm.initialState none
      z0.reverse z0.reverse (fun _ => [])
    simp only [List.map_reverse, List.reverse_reverse, List.append_nil] at z9
    rw [← q33] at z9
    have z4 := q34 (e := M.inputAlphabet) (eOut := M.outputAlphabet)
      (const := BitstringEncoding.bitEncode z1) z0.reverse (M.outputsFun w)
    have z11 : embed (e := M.inputAlphabet) (eOut := M.outputAlphabet)
        (const := BitstringEncoding.bitEncode z1)
        (haltList M.tm (List.map M.outputAlphabet.invFun (BitstringEncoding.instBool.encode (L w))))
        z0.reverse =
        cfg (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
          (const := BitstringEncoding.bitEncode z1) .read
          (M.tm.initialState, none) [] z0.reverse [] []
          (Function.update (fun _ => []) M.tm.k₁ [M.outputAlphabet.symm (L w)]) := by
      have z16 : List.map M.outputAlphabet.invFun (BitstringEncoding.instBool.encode (L w)) =
          [M.outputAlphabet.symm (L w)] := z15
      simp only [z16, haltList, embed, cfg]
      congr 1
      funext k
      cases k with
      | inl s => cases s <;> simp [mk]
      | inr k =>
        by_cases hk : k = M.tm.k₁
        · subst hk
          simp [mk]
        · simp [mk, hk]
    rw [z11] at z4
    have z3 := q22 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
      (const := BitstringEncoding.bitEncode z1) M.tm.initialState
      (M.outputAlphabet.symm (L w)) z0.reverse
    have z19 : M.outputAlphabet (M.outputAlphabet.symm (L w)) = L w := by simp
    rw [z19] at z3
    have z12 : z0.reverse.length = z0.length := by simp
    have z8 : M.time.eval (BitstringEncoding.instList.encode w).length =
        M.time.eval z0.length := rfl
    cases hLw : L w with
    | true =>
      simp only [hLw, ite_true] at z3 z4 ⊢
      have z5 := q25 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
        (const := BitstringEncoding.bitEncode z1) M.tm.initialState (some true)
        z0.reverse [] (fun _ => [])
      simp only [List.reverse_reverse, List.append_nil] at z5
      rw [← q32] at z5
      refine (((z7.trans z9).trans z4).trans ((q1.single z3).trans z5)).mono ?_
      rw [z12, z8]
      omega
    | false =>
      simp only [hLw, ite_false] at z3 z4 ⊢
      have z18 := q28 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
        (const := BitstringEncoding.bitEncode z1) M.tm.initialState (some false)
        z0.reverse (fun _ => [])
      have z6 := q30 (M := M.tm) (e := M.inputAlphabet) (eOut := M.outputAlphabet)
        (const := BitstringEncoding.bitEncode z1) (M.tm.initialState, none) (fun _ => [])
      rw [← q32] at z6
      refine (((z7.trans z9).trans z4).trans
        (((q1.single z3).trans z18).trans (q1.single z6))).mono ?_
      rw [z12, z8]
      omega
  have z23 : List.map ((Equiv.refl Bool : z2.Γ z2.k₀ ≃ Bool).invFun)
      (BitstringEncoding.bitEncode w) = z0 := by
    simp [z0, List.map_id]
  have z21 : List.map ((Equiv.refl Bool : z2.Γ z2.k₁ ≃ Bool).invFun)
      (BitstringEncoding.bitEncode (if L w then w else z1)) =
      if L w then z0 else BitstringEncoding.bitEncode z1 := by
    cases h : L w <;> simp [z0, h, BitstringEncoding.bitEncode, List.map_id]
  have z14 : TM2OutputsInTime z2 z0
      (some (if L w then z0 else BitstringEncoding.bitEncode z1))
      ((M.time + 3 * Polynomial.X + 5).eval z0.length) :=
    Classical.choice (by
      obtain ⟨n, hle, he⟩ := z22.mono z10
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  have z20 : List.map ((Equiv.refl Bool : z2.Γ z2.k₀ ≃ Bool).invFun)
      (BitstringEncoding.instList.encode w) = z0 := z23
  have z17 : List.map ((Equiv.refl Bool : z2.Γ z2.k₁ ≃ Bool).invFun)
      (BitstringEncoding.instList.encode (if L w then w else z1)) =
      if L w then z0 else BitstringEncoding.bitEncode z1 := by
    cases h : L w <;> simpa [h, z0, BitstringEncoding.bitEncode] using z21
  rw (config := { transparency := .default }) [z20, z17]
  have z13 : (BitstringEncoding.instList.encode w).length = z0.length := rfl
  rw (config := { transparency := .default }) [z13]
  exact z14
