import OMAStatements.S_mo_509988
import Mathlib

/-!
# Proof of MO 509988: Set-theoretic solutions to the Yang-Baxter equation and racks

This file proves `OMA.S_mo_509988.main`: for every finite set-theoretic solution `(X, r)` of the
Yang-Baxter equation, there exists a finite left rack `(Y, op)` such that for every `n : ℕ` and
every braid word `w`, if `w` acts trivially on `Fin n → Y` via `rackR op h`, then `w` acts
trivially on `Fin n → X` via `r`.

## Attribution and Proof Outline

Follows the minimal-rank spectator exchange and orbitwise-injectivity construction of Shannon
Morris (MathOverflow 509988):
1. Define the right-coordinate transformation monoid `gWord r U` and its minimum image size `k`.
2. Define the bijective spectator exchange `passOne` / `exchange`, proving equivariance with the
   braid action and `J r n (H_{U,n} x) = gWord r U ∘ J r n x`.
3. Establish `min_U |im H_{U,n}| = k^n` via tail decomposition and a counting bound for aligned
   blocks containing a minimal-rank word `u₀`.
4. Deduce surjectivity of `h^n ∘ J r n` onto `W^n`, rank `k` of any attaining word, and
   orbitwise injectivity of `J r n` and `K_n = h^n ∘ J r n`.
5. Transfer `r` from `A = im H_{U,2}` to `W × W` via `J r 2|_A` to obtain the left rack
   `(W, op)`, prove intertwining `K_n (act r n w x) = act (rackR op h) n w (K_n x)` for all `n`
   and all braid words `w`, deduce left-distributivity from surjectivity of `K_3`, and conclude
   kernel inclusion from orbitwise injectivity of `K_n`.
-/

namespace MO509988Proof

open OMA.S_mo_509988

section BasicDefs

variable {X : Type} (r : X × X ≃ X × X)

/-- Right-coordinate map `g_b(a) = (r (a, b)).2`. -/
private def gMap (b a : X) : X := (r (a, b)).2

/-- Action of a word `U` by successive `gMap` applications (`g_{UV} = g_V ∘ g_U`). -/
private def gWord : List X → X → X
  | [], a => a
  | b :: U, a => gWord U (gMap r b a)

private lemma gWord_nil (a : X) : gWord r [] a = a := rfl

private lemma gWord_cons (b : X) (U : List X) (a : X) :
    gWord r (b :: U) a = gWord r U (gMap r b a) := rfl

private lemma gWord_append (U V : List X) (a : X) :
    gWord r (U ++ V) a = gWord r V (gWord r U a) := by
  induction U generalizing a with
  | nil => rfl
  | cons b U ih => exact ih (gMap r b a)

/-- Last-coordinate identity of the Yang-Baxter equation: `g_c ∘ g_b = g_{g_c(b)} ∘ g_{f_b(c)}`. -/
private lemma ybe_last (hr : IsYBE r) (a b c : X) :
    gMap r (r (b, c)).2 (gMap r (r (b, c)).1 a) = gMap r c (gMap r b a) := by
  have h := congrArg (fun t => t.2.2) (hr a b c)
  simpa [gMap] using h

private lemma gWord_swap_head (hr : IsYBE r) (b c : X) (U : List X) (a : X) :
    gWord r ((r (b, c)).1 :: (r (b, c)).2 :: U) a = gWord r (b :: c :: U) a := by
  simp only [gWord_cons]
  rw [ybe_last r hr a b c]

end BasicDefs

section StepHelpers

variable {X : Type} (r : X × X ≃ X × X)

private lemma step_of_ge {n : ℕ} (g : ℕ × Bool) (h : ¬ (g.1 + 1 < n)) (x : Fin n → X) :
    step r n g x = x := by
  simp [step, h]

private lemma step_true_false {n : ℕ} (i : ℕ) (x : Fin n → X) :
    step r n (i, true) (step r n (i, false) x) = x := by
  by_cases h : i + 1 < n
  · simp only [step, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    set fi : Fin n := ⟨i, by omega⟩
    set fj : Fin n := ⟨i + 1, h⟩
    have hij : fi ≠ fj := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [fi, fj] at this
      omega
    have h1 : Function.update (Function.update x fi (r.symm (x fi, x fj)).1) fj
        (r.symm (x fi, x fj)).2 fi = (r.symm (x fi, x fj)).1 := by
      rw [Function.update_of_ne hij, Function.update_self]
    have h2 : Function.update (Function.update x fi (r.symm (x fi, x fj)).1) fj
        (r.symm (x fi, x fj)).2 fj = (r.symm (x fi, x fj)).2 := by
      rw [Function.update_self]
    rw [h1, h2, Prod.mk.eta, r.apply_symm_apply]
    funext k
    by_cases hkj : k = fj
    · subst hkj; simp
    · by_cases hki : k = fi
      · subst hki; simp [hij]
      · simp [hkj, hki]
  · simp [step, h]

private lemma step_false_true {n : ℕ} (i : ℕ) (x : Fin n → X) :
    step r n (i, false) (step r n (i, true) x) = x := by
  by_cases h : i + 1 < n
  · simp only [step, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    set fi : Fin n := ⟨i, by omega⟩
    set fj : Fin n := ⟨i + 1, h⟩
    have hij : fi ≠ fj := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [fi, fj] at this
      omega
    have h1 : Function.update (Function.update x fi (r (x fi, x fj)).1) fj
        (r (x fi, x fj)).2 fi = (r (x fi, x fj)).1 := by
      rw [Function.update_of_ne hij, Function.update_self]
    have h2 : Function.update (Function.update x fi (r (x fi, x fj)).1) fj
        (r (x fi, x fj)).2 fj = (r (x fi, x fj)).2 := by
      rw [Function.update_self]
    rw [h1, h2, Prod.mk.eta, r.symm_apply_apply]
    funext k
    by_cases hkj : k = fj
    · subst hkj; simp
    · by_cases hki : k = fi
      · subst hki; simp [hij]
      · simp [hkj, hki]
  · simp [step, h]

private lemma step_cons_zero {m : ℕ} (a b : X) (t : Fin m → X) :
    step r (m + 2) (0, true) (Fin.cons a (Fin.cons b t)) =
      Fin.cons (r (a, b)).1 (Fin.cons (r (a, b)).2 t) := by
  have h : 0 + 1 < m + 2 := by omega
  simp only [step, h, ↓reduceDIte, ↓reduceIte]
  funext k
  refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun k'' => ?_) k') k
  · have hne : (0 : Fin (m + 2)) ≠ ⟨1, h⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
    rw [Function.update_of_ne hne, h0, Function.update_self]
    rfl
  · have heq : (0 : Fin (m + 1)).succ = ⟨1, h⟩ := by ext; simp
    rw [heq, Function.update_self]
    rfl
  · have hne1 : k''.succ.succ ≠ ⟨1, h⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have hne0 : k''.succ.succ ≠ ⟨0, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
    rfl

private lemma step_cons_succ {m : ℕ} (i : ℕ) (a : X) (t : Fin m → X) :
    step r (m + 1) (i + 1, true) (Fin.cons a t) = Fin.cons a (step r m (i, true) t) := by
  by_cases h : i + 1 < m
  · have h' : (i + 1) + 1 < m + 1 := by omega
    simp only [step, h, h', ↓reduceDIte, ↓reduceIte]
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · have hne1 : (0 : Fin (m + 1)) ≠ ⟨i + 1 + 1, h'⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have hne0 : (0 : Fin (m + 1)) ≠ ⟨i + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
      rfl
    · have hs1 : (⟨i + 1, h⟩ : Fin m).succ = (⟨i + 1 + 1, h'⟩ : Fin (m + 1)) := by ext; simp
      have hs0 : (⟨i, by omega⟩ : Fin m).succ = (⟨i + 1, by omega⟩ : Fin (m + 1)) := by ext; simp
      have hval1 : Fin.cons (α := fun _ => X) a t (⟨i + 1, by omega⟩ : Fin (m + 1)) = t ⟨i, by omega⟩ := by
        rw [← hs0]; rfl
      have hval2 : Fin.cons (α := fun _ => X) a t (⟨i + 1 + 1, h'⟩ : Fin (m + 1)) = t ⟨i + 1, h⟩ := by
        rw [← hs1]; rfl
      rw [hval1, hval2]
      by_cases hk1 : k' = ⟨i + 1, h⟩
      · subst hk1
        rw [Fin.cons_succ, hs1, Function.update_self, Function.update_self]
      · have hk1' : k'.succ ≠ ⟨i + 1 + 1, h'⟩ := by
          rw [← hs1]; exact fun heq => hk1 (Fin.succ_injective _ heq)
        rw [Function.update_of_ne hk1', Fin.cons_succ, Function.update_of_ne hk1]
        by_cases hk0 : k' = ⟨i, by omega⟩
        · subst hk0
          rw [hs0, Function.update_self, Function.update_self]
        · have hk0' : k'.succ ≠ ⟨i + 1, by omega⟩ := by
            rw [← hs0]; exact fun heq => hk0 (Fin.succ_injective _ heq)
          rw [Function.update_of_ne hk0', Function.update_of_ne hk0]
          rfl
  · have h' : ¬ ((i + 1) + 1 < m + 1) := by omega
    simp [step, h, h']

private lemma gWord_ofFn_step_true (hr : IsYBE r) :
    ∀ {n : ℕ} (i : ℕ) (x : Fin n → X) (a : X),
      gWord r (List.ofFn (step r n (i, true) x)) a = gWord r (List.ofFn x) a
  | 0, _, _, _ => rfl
  | 1, i, x, a => by
    have h : ¬ (i + 1 < 1) := by omega
    rw [step_of_ge r (i, true) h]
  | m + 2, 0, x, a => by
    have hx : x = Fin.cons (x 0) (Fin.cons (x 1) (fun k : Fin m => x k.succ.succ)) := by
      funext k
      refine Fin.cases rfl (fun k' => Fin.cases rfl (fun k'' => rfl) k') k
    conv_lhs => rw [hx, step_cons_zero]
    conv_rhs => rw [hx]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    exact gWord_swap_head r hr (x 0) (x 1) _ a
  | m + 2, i + 1, x, a => by
    have hx : x = Fin.cons (x 0) (fun k : Fin (m + 1) => x k.succ) := by
      funext k; refine Fin.cases rfl (fun k' => rfl) k
    conv_lhs => rw [hx, step_cons_succ, List.ofFn_succ]
    conv_rhs => rw [hx, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, gWord_cons]
    exact gWord_ofFn_step_true hr i (fun k => x k.succ) (gMap r (x 0) a)

end StepHelpers

section SpectatorExchange

variable {X : Type} (r : X × X ≃ X × X)

/-- Pass a single spectator `b` from right to left through an `n`-tuple `x`. -/
private def passOne : ∀ (n : ℕ), (Fin n → X) → X → X × (Fin n → X)
  | 0, x, b => (b, x)
  | n + 1, x, b =>
    let res := passOne n (fun i => x i.succ) b
    let p := r (x 0, res.1)
    (p.1, Fin.cons p.2 res.2)

private lemma passOne_cons {n : ℕ} (a : X) (t : Fin n → X) (b : X) :
    passOne r (n + 1) (Fin.cons a t) b =
      let res := passOne r n t b
      let p := r (a, res.1)
      (p.1, Fin.cons p.2 res.2) := rfl

private lemma passOne_bijective :
    ∀ n : ℕ, Function.Bijective (fun p : (Fin n → X) × X => passOne r n p.1 p.2)
  | 0 => ⟨fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h => by
      simp only [passOne, Prod.mk.injEq] at h
      exact Prod.ext (funext fun i => Fin.elim0 i) h.1,
    fun ⟨o, y⟩ => ⟨(Fin.elim0, o), Prod.ext rfl (funext fun i => Fin.elim0 i)⟩⟩
  | n + 1 => by
    have ih := passOne_bijective n
    constructor
    · rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
      simp only [passOne, Prod.mk.injEq] at h
      have h0 : (r (x₁ 0, (passOne r n (fun i => x₁ i.succ) b₁).1)).2 =
          (r (x₂ 0, (passOne r n (fun i => x₂ i.succ) b₂).1)).2 := by
        simpa using congrArg (fun f => f 0) h.2
      have htail : (passOne r n (fun i => x₁ i.succ) b₁).2 =
          (passOne r n (fun i => x₂ i.succ) b₂).2 := by
        funext i
        simpa using congrArg (fun f => f i.succ) h.2
      have hr_eq : r (x₁ 0, (passOne r n (fun i => x₁ i.succ) b₁).1) =
          r (x₂ 0, (passOne r n (fun i => x₂ i.succ) b₂).1) := Prod.ext h.1 h0
      have hin := r.injective hr_eq
      have hres : (fun p : (Fin n → X) × X => passOne r n p.1 p.2) (fun i : Fin n => x₁ i.succ, b₁) =
          (fun p : (Fin n → X) × X => passOne r n p.1 p.2) (fun i : Fin n => x₂ i.succ, b₂) :=
        Prod.ext (congrArg Prod.snd hin) htail
      have hih := ih.1 hres
      have hx0 : x₁ 0 = x₂ 0 := congrArg Prod.fst hin
      have hxt : (fun i : Fin n => x₁ i.succ) = (fun i : Fin n => x₂ i.succ) := congrArg Prod.fst hih
      have hb : b₁ = b₂ := congrArg Prod.snd hih
      refine Prod.ext ?_ hb
      funext k
      refine Fin.cases hx0 (fun k' => congrFun hxt k') k
    · rintro ⟨o, y⟩
      obtain ⟨⟨a, c⟩, hac⟩ := r.surjective (o, y 0)
      obtain ⟨⟨t, b⟩, htb⟩ := ih.2 (c, fun i => y i.succ)
      refine ⟨(Fin.cons a t, b), ?_⟩
      simp only [passOne_cons, htb, hac]
      refine Prod.ext rfl ?_
      funext k
      refine Fin.cases rfl (fun k' => rfl) k

private lemma passOne_step_true (hr : IsYBE r) :
    ∀ {n : ℕ} (i : ℕ) (x : Fin n → X) (b : X),
      passOne r n (step r n (i, true) x) b =
        ((passOne r n x b).1, step r n (i, true) (passOne r n x b).2)
  | 0, _, _, _ => rfl
  | 1, i, x, b => by
    have h : ¬ (i + 1 < 1) := by omega
    simp [step_of_ge r (i, true) h]
  | m + 2, 0, x, b => by
    have hx : x = Fin.cons (x 0) (Fin.cons (x 1) (fun k : Fin m => x k.succ.succ)) := by
      funext k
      refine Fin.cases rfl (fun k' => Fin.cases rfl (fun k'' => rfl) k') k
    conv_lhs => rw [hx, step_cons_zero]
    conv_rhs => rw [hx]
    set res := passOne r m (fun k : Fin m => x k.succ.succ) b
    simp only [passOne_cons, step_cons_zero]
    have hy := hr (x 0) (x 1) res.1
    have hy1 := congrArg Prod.fst hy
    have hy2 := congrArg (fun t => t.2.1) hy
    have hy3 := congrArg (fun t => t.2.2) hy
    dsimp only at hy1 hy2 hy3
    refine Prod.ext hy1.symm ?_
    rw [hy2, hy3]
  | m + 2, i + 1, x, b => by
    have hx : x = Fin.cons (x 0) (fun k : Fin (m + 1) => x k.succ) := by
      funext k; refine Fin.cases rfl (fun k' => rfl) k
    conv_lhs => rw [hx, step_cons_succ]
    conv_rhs => rw [hx]
    simp only [passOne_cons]
    rw [passOne_step_true hr i (fun k => x k.succ) b]
    rw [step_cons_succ]

private lemma passOne_step (hr : IsYBE r) {n : ℕ} (g : ℕ × Bool) (x : Fin n → X) (b : X) :
    passOne r n (step r n g x) b = ((passOne r n x b).1, step r n g (passOne r n x b).2) := by
  rcases g with ⟨i, _ | _⟩
  · set x' := step r n (i, false) x
    have hxeq : x = step r n (i, true) x' := (step_true_false r i x).symm
    have h := passOne_step_true r hr i x' b
    rw [← hxeq] at h
    have h1 : (passOne r n x b).1 = (passOne r n x' b).1 := by
      simpa using congrArg Prod.fst h
    have h2 : (passOne r n x b).2 = step r n (i, true) (passOne r n x' b).2 := by
      simpa using congrArg Prod.snd h
    refine Prod.ext h1.symm ?_
    rw [h2, step_false_true]
  · exact passOne_step_true r hr i x b

/-- Pass a spectator word `U` through an `n`-tuple `x`, returning `(emittedWord, finalTuple)`. -/
private def exchange (n : ℕ) : (Fin n → X) → List X → List X × (Fin n → X)
  | x, [] => ([], x)
  | x, b :: U =>
    let p := passOne r n x b
    let q := exchange n p.2 U
    (p.1 :: q.1, q.2)

private lemma exchange_nil {n : ℕ} (x : Fin n → X) : exchange r n x [] = ([], x) := rfl

private lemma exchange_cons {n : ℕ} (x : Fin n → X) (b : X) (U : List X) :
    exchange r n x (b :: U) =
      let p := passOne r n x b
      let q := exchange r n p.2 U
      (p.1 :: q.1, q.2) := rfl

private lemma exchange_length {n : ℕ} (x : Fin n → X) (U : List X) :
    (exchange r n x U).1.length = U.length := by
  induction U generalizing x with
  | nil => rfl
  | cons b U ih => simp [exchange_cons, ih]

private lemma exchange_append {n : ℕ} (x : Fin n → X) (U V : List X) :
    exchange r n x (U ++ V) =
      let q₁ := exchange r n x U
      let q₂ := exchange r n q₁.2 V
      (q₁.1 ++ q₂.1, q₂.2) := by
  induction U generalizing x with
  | nil => simp [exchange_nil]
  | cons b U ih =>
    simp only [List.cons_append, exchange_cons]
    rw [ih]

private lemma exchange_step (hr : IsYBE r) {n : ℕ} (g : ℕ × Bool) (x : Fin n → X) (U : List X) :
    exchange r n (step r n g x) U =
      ((exchange r n x U).1, step r n g (exchange r n x U).2) := by
  induction U generalizing x with
  | nil => rfl
  | cons b U ih =>
    simp only [exchange_cons]
    rw [passOne_step r hr g x b, ih]

private lemma exchange_act (hr : IsYBE r) {n : ℕ} (w : List (ℕ × Bool)) (x : Fin n → X)
    (U : List X) :
    exchange r n (act r n w x) U =
      ((exchange r n x U).1, act r n w (exchange r n x U).2) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    change exchange r n (step r n g (act r n w x)) U =
      ((exchange r n x U).1, step r n g (act r n w (exchange r n x U).2))
    rw [exchange_step r hr g _ U, ih]

/-- Bijectivity of `exchange` on pairs of tuples and words of fixed length `L`. -/
private lemma exchange_injective (n : ℕ) :
    ∀ {L : ℕ} {x₁ x₂ : Fin n → X} {U₁ U₂ : List X},
      U₁.length = L → U₂.length = L →
      exchange r n x₁ U₁ = exchange r n x₂ U₂ → x₁ = x₂ ∧ U₁ = U₂
  | 0, _, _, [], [], _, _, h => by
    simp only [exchange_nil, Prod.mk.injEq] at h
    exact ⟨h.2, rfl⟩
  | L + 1, x₁, x₂, b₁ :: U₁, b₂ :: U₂, hL₁, hL₂, h => by
    simp only [exchange_cons, Prod.mk.injEq, List.cons.injEq] at h
    have hL₁' : U₁.length = L := by simpa using hL₁
    have hL₂' : U₂.length = L := by simpa using hL₂
    have htail : exchange r n (passOne r n x₁ b₁).2 U₁ =
        exchange r n (passOne r n x₂ b₂).2 U₂ := Prod.ext h.1.2 h.2
    obtain ⟨hy, hU⟩ := exchange_injective n hL₁' hL₂' htail
    have hp : (fun p : (Fin n → X) × X => passOne r n p.1 p.2) (x₁, b₁) =
        (fun p : (Fin n → X) × X => passOne r n p.1 p.2) (x₂, b₂) := Prod.ext h.1.1 hy
    have hpb := (passOne_bijective r n).1 hp
    have hb : b₁ = b₂ := congrArg Prod.snd hpb
    exact ⟨congrArg Prod.fst hpb, by rw [hb, hU]⟩

/-- Tail decomposition of `exchange` on `Fin (n + 1) → X`. -/
private lemma exchange_cons_snd {n : ℕ} (a : X) (t : Fin n → X) (U : List X) :
    (exchange r (n + 1) (Fin.cons a t) U).2 =
      Fin.cons (gWord r (exchange r n t U).1 a) (exchange r n t U).2 := by
  induction U generalizing a t with
  | nil => rfl
  | cons b U ih =>
    simp only [exchange_cons, passOne_cons, gWord_cons]
    exact ih (gMap r (passOne r n t b).1 a) (passOne r n t b).2

private lemma exchange_one_snd (a : X) (U : List X) :
    (exchange r 1 (fun _ => a) U).2 = fun _ => gWord r U a := by
  induction U generalizing a with
  | nil => funext i; rfl
  | cons b U ih =>
    simp only [exchange_cons, gWord_cons]
    have h1 : (passOne r 1 (fun _ => a) b).2 = fun _ => gMap r b a := by
      funext i; fin_cases i; rfl
    rw [h1, ih]

private lemma passOne_snoc :
    ∀ {n : ℕ} (x : Fin n → X) (a b : X),
      passOne r (n + 1) (Fin.snoc x a) b =
        let p := r (a, b)
        let res := passOne r n x p.1
        (res.1, Fin.snoc res.2 p.2)
  | 0, x, a, b => by
    refine Prod.ext rfl ?_
    funext i; fin_cases i; rfl
  | m + 1, x, a, b => by
    have h0 : Fin.snoc (α := fun _ => X) x a 0 = x 0 := by
      have hz : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [hz, Fin.snoc_castSucc]
    have ht : (fun i : Fin (m + 1) => Fin.snoc (α := fun _ => X) x a i.succ) =
        Fin.snoc (α := fun _ => X) (fun i : Fin m => x i.succ) a := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · have h1 : j.castSucc.succ = j.succ.castSucc := by ext; simp
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    change (let res := passOne r (m + 1) (fun i => Fin.snoc (α := fun _ => X) x a i.succ) b
      let p := r (Fin.snoc (α := fun _ => X) x a 0, res.1)
      (p.1, Fin.cons (α := fun _ => X) p.2 res.2)) = _
    rw [h0, ht, passOne_snoc]
    dsimp only [passOne]
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have hz : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [hz, Fin.snoc_castSucc, Fin.cons_zero]
    · simp only [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp
        rw [Fin.snoc_castSucc, h1, Fin.snoc_castSucc, Fin.cons_succ]

/-- Rightmost-coordinate decomposition of `exchange` on `Fin (n + 1) → X`. -/
private lemma exchange_snoc {n : ℕ} (x : Fin n → X) (a : X) (U : List X) :
    exchange r (n + 1) (Fin.snoc x a) U =
      let e₁ := exchange r 1 (fun _ => a) U
      let e₂ := exchange r n x e₁.1
      (e₂.1, Fin.snoc e₂.2 (gWord r U a)) := by
  induction U generalizing x a with
  | nil =>
    refine Prod.ext rfl ?_
    funext i; rfl
  | cons b U ih =>
    simp only [exchange_cons, passOne_snoc, gWord_cons]
    have h1 : passOne r 1 (fun _ => a) b = ((r (a, b)).1, fun _ => gMap r b a) := by
      refine Prod.ext rfl ?_
      funext i; fin_cases i; rfl
    rw [h1]
    have htail := ih (passOne r n x (r (a, b)).1).2 (gMap r b a)
    dsimp only [gMap] at htail ⊢
    rw [htail]

end SpectatorExchange

section JMap

variable {X : Type} (r : X × X ≃ X × X)

/-- The map `J_n : X^n → X^n` with `J_n(x)_i = g_{x_{n-1}} ⋯ g_{x_{i+1}}(x_i)`. -/
private def J : ∀ (n : ℕ), (Fin n → X) → (Fin n → X)
  | 0, x => x
  | n + 1, x =>
    Fin.cons (gWord r (List.ofFn (fun i : Fin n => x i.succ)) (x 0))
      (J n (fun i => x i.succ))

private lemma J_cons {n : ℕ} (a : X) (t : Fin n → X) :
    J r (n + 1) (Fin.cons a t) = Fin.cons (gWord r (List.ofFn t) a) (J r n t) := rfl

/-- Equation (1) for one spectator `b`, paired with the suffix-word transport identity. -/
private lemma passOne_J_and_gWord (hr : IsYBE r) :
    ∀ (n : ℕ) (x : Fin n → X) (b : X),
      (∀ z : X, gWord r (List.ofFn (passOne r n x b).2) (gMap r (passOne r n x b).1 z) =
        gMap r b (gWord r (List.ofFn x) z)) ∧
      J r n (passOne r n x b).2 = fun i => gMap r b (J r n x i)
  | 0, x, b => ⟨fun z => rfl, funext fun i => Fin.elim0 i⟩
  | n + 1, x, b => by
    obtain ⟨ih1, ih2⟩ := passOne_J_and_gWord hr n (fun i => x i.succ) b
    set res := passOne r n (fun i => x i.succ) b
    constructor
    · intro z
      simp only [passOne, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, gWord_cons]
      rw [ybe_last r hr z (x 0) res.1]
      exact ih1 (gMap r (x 0) z)
    · funext k
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp only [passOne, J, Fin.cons_zero, Fin.cons_succ]
        exact ih1 (x 0)
      · simp only [passOne, J, Fin.cons_succ]
        exact congrFun ih2 k'

/-- Equation (1): `J_n(H_{U,n}(x)) = g_U^{\times n}(J_n(x))`. -/
private lemma J_exchange (hr : IsYBE r) {n : ℕ} (x : Fin n → X) (U : List X) :
    J r n (exchange r n x U).2 = fun i => gWord r U (J r n x i) := by
  induction U generalizing x with
  | nil => rfl
  | cons b U ih =>
    simp only [exchange_cons, gWord_cons]
    rw [ih (passOne r n x b).2, (passOne_J_and_gWord r hr n x b).2]

end JMap

section MinRankBase

variable {X : Type} [Fintype X] [DecidableEq X] (r : X × X ≃ X × X)

/-- Rank (image cardinality) of the word action `gWord r u`. -/
private def wordRank (u : List X) : ℕ :=
  (Finset.univ.image (gWord r u)).card

private lemma wordRank_le_card (u : List X) : wordRank r u ≤ Fintype.card X :=
  Finset.card_le_univ _

private lemma wordRank_append_le_left (u v : List X) : wordRank r (u ++ v) ≤ wordRank r u := by
  unfold wordRank
  have h : Finset.univ.image (gWord r (u ++ v)) =
      (Finset.univ.image (gWord r u)).image (gWord r v) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, gWord_append]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨gWord r u a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  rw [h]
  exact Finset.card_image_le

private lemma wordRank_append_le_right (u v : List X) : wordRank r (u ++ v) ≤ wordRank r v := by
  unfold wordRank
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_image, Finset.mem_univ, true_and, gWord_append] at hz ⊢
  obtain ⟨a, rfl⟩ := hz
  exact ⟨gWord r u a, rfl⟩

private lemma wordRank_infix_le {u v : List X} (h : u <:+: v) : wordRank r v ≤ wordRank r u := by
  obtain ⟨s, t, rfl⟩ := h
  calc wordRank r (s ++ u ++ t)
      ≤ wordRank r (s ++ u) := wordRank_append_le_left r (s ++ u) t
    _ ≤ wordRank r u := wordRank_append_le_right r s u

/-- Minimal achievable rank `k` of `gWord r u` over all words `u : List X`. -/
private noncomputable def minRank : ℕ :=
  open Classical in
  Nat.find (⟨Fintype.card X, [], by
    unfold wordRank
    have : Finset.univ.image (gWord r []) = Finset.univ := by
      ext z; simp [gWord_nil]
    rw [this, Finset.card_univ]⟩ : ∃ m, ∃ u : List X, wordRank r u = m)

private lemma exists_word_minRank : ∃ u : List X, wordRank r u = minRank r := by
  classical
  exact Nat.find_spec (⟨Fintype.card X, [], by
    unfold wordRank
    have : Finset.univ.image (gWord r []) = Finset.univ := by
      ext z; simp [gWord_nil]
    rw [this, Finset.card_univ]⟩ : ∃ m, ∃ u : List X, wordRank r u = m)

private lemma minRank_le (u : List X) : minRank r ≤ wordRank r u := by
  classical
  exact Nat.find_min' _ ⟨u, rfl⟩

private lemma minRank_le_card : minRank r ≤ Fintype.card X := by
  obtain ⟨u, hu⟩ := exists_word_minRank r
  rw [← hu]
  exact wordRank_le_card r u

private lemma image_append_eq_of_minRank {u : List X} (hu : wordRank r u = minRank r)
    (t : List X) :
    Finset.univ.image (gWord r (t ++ u)) = Finset.univ.image (gWord r u) := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and, gWord_append] at hz ⊢
    obtain ⟨a, rfl⟩ := hz
    exact ⟨gWord r t a, rfl⟩
  · change wordRank r u ≤ wordRank r (t ++ u)
    rw [hu]
    exact minRank_le r (t ++ u)

/-- Surjectivity of `h^n ∘ J_n` onto `(im h)^n` when `wordRank r u = minRank r`. -/
private lemma surj_gWord_J {u : List X} (hu : wordRank r u = minRank r) :
    ∀ (n : ℕ) (v : Fin n → X),
      (∀ i, v i ∈ Finset.univ.image (gWord r u)) →
      ∃ x : Fin n → X, ∀ i, gWord r u (J r n x i) = v i
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1, v, hv => by
    obtain ⟨t, ht⟩ := surj_gWord_J hu n (fun i => v i.succ) (fun i => hv i.succ)
    have h0 : v 0 ∈ Finset.univ.image (gWord r (List.ofFn t ++ u)) := by
      rw [image_append_eq_of_minRank r hu (List.ofFn t)]
      exact hv 0
    simp only [Finset.mem_image, Finset.mem_univ, true_and, gWord_append] at h0
    obtain ⟨a, ha⟩ := h0
    refine ⟨Fin.cons a t, fun i => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [J_cons] using ha
    · simpa [J_cons] using ht i'

end MinRankBase

section MinRankAndRack

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (r : X × X ≃ X × X)

private lemma wordRank_pos (u : List X) : 0 < wordRank r u := by
  unfold wordRank
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)

private lemma minRank_pos : 0 < minRank r := by
  obtain ⟨u, hu⟩ := exists_word_minRank r
  rw [← hu]
  exact wordRank_pos r u

/-- Lower bound in Equation (2): `k^n ≤ |im H_{U,n}|`. -/
private lemma minRank_pow_le_card_image :
    ∀ (n : ℕ) (U : List X),
      (minRank r) ^ n ≤ (Finset.univ.image (fun x : Fin n → X => (exchange r n x U).2)).card
  | 0, U => by
    simp only [pow_zero]
    exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  | n + 1, U => by
    set S := Finset.univ.image (fun t : Fin n → X => (exchange r n t U).2)
    set T := Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x U).2)
    have hih : (minRank r) ^ n ≤ S.card := minRank_pow_le_card_image n U
    have hfiber : ∀ s ∈ S,
        minRank r ≤ (T.filter (fun y => (fun i : Fin n => y i.succ) = s)).card := by
      intro s hs
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨t, rfl⟩ := hs
      let f : X → (Fin (n + 1) → X) := fun a => Fin.cons a (exchange r n t U).2
      have hfinj : Function.Injective f := fun a₁ a₂ h => by
        simpa [f] using congrArg (fun g => g 0) h
      have hsub : (Finset.univ.image (gWord r (exchange r n t U).1)).image f ⊆
          T.filter (fun y => (fun i : Fin n => y i.succ) = (exchange r n t U).2) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨z, ⟨a, rfl⟩, rfl⟩ := hy
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨Fin.cons a t, exchange_cons_snd r a t U⟩
        · funext i; rfl
      calc minRank r
          ≤ wordRank r (exchange r n t U).1 := minRank_le r _
        _ = ((Finset.univ.image (gWord r (exchange r n t U).1)).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (T.filter (fun y => (fun i : Fin n => y i.succ) = (exchange r n t U).2)).card :=
            Finset.card_le_card hsub
    have hsum : S.card * minRank r ≤
        ∑ s ∈ S, (T.filter (fun y => (fun i : Fin n => y i.succ) = s)).card := by
      calc S.card * minRank r
          = ∑ _s ∈ S, minRank r := by simp
        _ ≤ ∑ s ∈ S, (T.filter (fun y => (fun i : Fin n => y i.succ) = s)).card :=
            Finset.sum_le_sum hfiber
    have hpart : ∑ s ∈ S, (T.filter (fun y => (fun i : Fin n => y i.succ) = s)).card ≤ T.card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hy
        obtain ⟨_, _, hyT, _⟩ := hy
        exact hyT
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun y hy₁ hy₂ => by
          rw [Finset.mem_filter] at hy₁ hy₂
          exact hne (hy₁.2.symm.trans hy₂.2)
    calc (minRank r) ^ (n + 1)
        = (minRank r) ^ n * minRank r := pow_succ _ _
      _ ≤ S.card * minRank r := Nat.mul_le_mul_right _ hih
      _ ≤ T.card := le_trans hsum hpart

/-- Helper: extracting the `b`-th aligned block of length `L` from a word of length `L * q`. -/
private def blockOf {L q : ℕ} (w : Fin (L * q) → X) (b : Fin q) : Fin L → X :=
  fun j => w ⟨b.1 * L + j.1, by
    have hb : b.1 + 1 ≤ q := b.2
    have hj : j.1 < L := j.2
    nlinarith⟩

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private lemma blockOf_infix {L q : ℕ} (w : Fin (L * q) → X) (b : Fin q) :
    List.ofFn (blockOf w b) <:+: List.ofFn w := by
  let s : List X := List.ofFn (fun i : Fin (b.1 * L) => w ⟨i.1, by
    have hb : b.1 + 1 ≤ q := b.2
    have hi : i.1 < b.1 * L := i.2
    nlinarith⟩)
  let t : List X := List.ofFn (fun i : Fin (L * q - (b.1 * L + L)) =>
    w ⟨b.1 * L + L + i.1, by
      have hb : b.1 + 1 ≤ q := b.2
      have hi : i.1 < L * q - (b.1 * L + L) := i.2
      omega⟩)
  refine ⟨s, t, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_append, List.length_ofFn, s, t]
    have hb : b.1 + 1 ≤ q := b.2
    have hle : b.1 * L + L ≤ L * q := by nlinarith
    omega
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    have hlen_s : s.length = b.1 * L := by simp [s]
    have hlen_m : (List.ofFn (blockOf w b)).length = L := by simp
    have hlen_sm : (s ++ List.ofFn (blockOf w b)).length = b.1 * L + L := by
      simp [hlen_s, hlen_m]
    by_cases h1 : i < b.1 * L
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp [s]
    · by_cases h2 : i < b.1 * L + L
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp [blockOf, hlen_s]
        congr 1; ext; dsimp only; omega
      · rw [List.getElem_append_right (by omega)]
        simp [t, hlen_s, hlen_m]
        congr 1; ext; dsimp only; omega

/-- Counting lemma: when `k < d`, for any `m` there exists `V` whose emitted word `O_{V,m}(t)`
contains a minimal-rank word `u₀` as a consecutive block for every `t : Fin m → X`. -/
private lemma exists_word_hitting_minRank (hkt : minRank r < Fintype.card X) (m : ℕ) :
    ∃ (u₀ : List X) (V : List X),
      wordRank r u₀ = minRank r ∧
      ∀ t : Fin m → X, u₀ <:+: (exchange r m t V).1 := by
  obtain ⟨u₀, hu₀⟩ := exists_word_minRank r
  set L := u₀.length
  have hLpos : 0 < L := by
    by_contra hL0
    have hnil : u₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hu₀
    have hcard : wordRank r [] = Fintype.card X := by
      unfold wordRank
      have : Finset.univ.image (gWord r []) = Finset.univ := by ext z; simp [gWord_nil]
      rw [this, Finset.card_univ]
    omega
  set d := Fintype.card X
  have hd_pos : 0 < d := Fintype.card_pos
  have hdL_pos : 0 < d ^ L := pow_pos hd_pos L
  set N := d ^ L - 1
  have hN_lt : N < d ^ L := Nat.sub_lt hdL_pos (by omega)
  have hratio : ((N : ℝ) / (d ^ L : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hN_lt
  have h0ratio : (0 : ℝ) ≤ (N : ℝ) / (d ^ L : ℝ) := by positivity
  have hpos_rhs : (0 : ℝ) < ((d ^ (2 * m) : ℕ) : ℝ)⁻¹ := by positivity
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hpos_rhs hratio
  have hq_nat : d ^ (2 * m) * N ^ q < (d ^ L) ^ q := by
    have hq' : ((N : ℝ) ^ q) / ((d ^ L : ℝ) ^ q) < ((d ^ (2 * m) : ℕ) : ℝ)⁻¹ := by
      rwa [div_pow] at hq
    have h1 : ((d ^ (2 * m) : ℕ) : ℝ) * ((N : ℝ) ^ q) < ((d ^ L : ℝ) ^ q) := by
      have hd2m_pos : (0 : ℝ) < ((d ^ (2 * m) : ℕ) : ℝ) := by positivity
      have hdLq_pos : (0 : ℝ) < ((d ^ L : ℝ) ^ q) := by positivity
      rw [div_lt_iff₀ hdLq_pos] at hq'
      have hmul := mul_lt_mul_of_pos_left hq' hd2m_pos
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd2m_pos), one_mul] at hmul
      exact hmul
    exact_mod_cast h1
  rw [← pow_mul] at hq_nat
  -- Define the target block `uVec : Fin L → X`
  let uVec : Fin L → X := fun j => u₀[j.1]'(j.2)
  have huVec : List.ofFn uVec = u₀ := by
    apply List.ext_getElem
    · simp [L]
    · intro i h₁ h₂; simp [uVec]
  -- Bad emitted vectors of length `L * q`: those with no aligned block equal to `uVec`
  let BadOut : Finset (Fin (L * q) → X) :=
    Finset.univ.filter (fun w => ∀ b : Fin q, blockOf w b ≠ uVec)
  have hBadOut_card : BadOut.card ≤ N ^ q := by
    let split : (Fin (L * q) → X) → (Fin q → Fin L → X) := fun w b => blockOf w b
    have hsplit_inj : Function.Injective split := by
      intro w₁ w₂ h
      funext idx
      let b : Fin q := ⟨idx.1 / L, Nat.div_lt_of_lt_mul idx.2⟩
      let j : Fin L := ⟨idx.1 % L, Nat.mod_lt _ hLpos⟩
      have hval := congrFun (congrFun h b) j
      dsimp only [split, blockOf] at hval
      have hidx : (⟨b.1 * L + j.1, by
        have hb : b.1 + 1 ≤ q := b.2; have hj : j.1 < L := j.2; nlinarith⟩ : Fin (L * q)) = idx := by
        ext; dsimp [b, j]; rw [mul_comm]; exact Nat.div_add_mod idx.1 L
      rwa [hidx] at hval
    let Avoid : Finset (Fin L → X) := Finset.univ.erase uVec
    have hAvoid_card : Avoid.card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have hsub : BadOut.image split ⊆ Fintype.piFinset (fun _ : Fin q => Avoid) := by
      intro f hf
      simp only [Finset.mem_image, BadOut, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨w, hw, rfl⟩ := hf
      rw [Fintype.mem_piFinset]
      intro b
      exact Finset.mem_erase.mpr ⟨hw b, Finset.mem_univ _⟩
    calc BadOut.card
        = (BadOut.image split).card := (Finset.card_image_of_injective _ hsplit_inj).symm
      _ ≤ (Fintype.piFinset (fun _ : Fin q => Avoid)).card := Finset.card_le_card hsub
      _ = N ^ q := by simp [Fintype.card_piFinset, hAvoid_card]
  -- Bad spectator words for a fixed tail `t`
  let emitVec (t : Fin m → X) (V : Fin (L * q) → X) : Fin (L * q) → X :=
    fun i => (exchange r m t (List.ofFn V)).1[i.1]'(by
      rw [exchange_length, List.length_ofFn]; exact i.2)
  have hemitVec_ofFn : ∀ t V, List.ofFn (emitVec t V) = (exchange r m t (List.ofFn V)).1 := by
    intro t V
    apply List.ext_getElem
    · simp [exchange_length]
    · intro i h₁ h₂; simp [emitVec]
  let BadV (t : Fin m → X) : Finset (Fin (L * q) → X) :=
    Finset.univ.filter (fun V => emitVec t V ∈ BadOut)
  have hBadV_card : ∀ t, (BadV t).card ≤ N ^ q * d ^ m := by
    intro t
    let phi : (Fin (L * q) → X) → (Fin (L * q) → X) × (Fin m → X) :=
      fun V => (emitVec t V, (exchange r m t (List.ofFn V)).2)
    have hphi_inj : Function.Injective phi := by
      intro V₁ V₂ h
      have h1' : emitVec t V₁ = emitVec t V₂ := by simpa [phi] using congrArg Prod.fst h
      have h1 : (exchange r m t (List.ofFn V₁)).1 = (exchange r m t (List.ofFn V₂)).1 := by
        rw [← hemitVec_ofFn t V₁, ← hemitVec_ofFn t V₂, h1']
      have h2 : (exchange r m t (List.ofFn V₁)).2 = (exchange r m t (List.ofFn V₂)).2 := by
        simpa [phi] using congrArg Prod.snd h
      have hex := exchange_injective r m (List.length_ofFn (f := V₁)) (List.length_ofFn (f := V₂))
        (Prod.ext h1 h2)
      exact List.ofFn_injective hex.2
    have hsub : (BadV t).image phi ⊆ BadOut ×ˢ (Finset.univ : Finset (Fin m → X)) := by
      intro p hp
      simp only [Finset.mem_image, BadV, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨V, hV, rfl⟩ := hp
      exact Finset.mem_product.mpr ⟨hV, Finset.mem_univ _⟩
    calc (BadV t).card
        = ((BadV t).image phi).card := (Finset.card_image_of_injective _ hphi_inj).symm
      _ ≤ (BadOut ×ˢ (Finset.univ : Finset (Fin m → X))).card := Finset.card_le_card hsub
      _ = BadOut.card * d ^ m := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ ≤ N ^ q * d ^ m := Nat.mul_le_mul_right _ hBadOut_card
  let AllBad : Finset (Fin (L * q) → X) := Finset.univ.biUnion BadV
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset (Fin (L * q) → X)).card := by
    have h1 : AllBad.card ≤ ∑ t : Fin m → X, (BadV t).card := Finset.card_biUnion_le
    have h2 : ∑ t : Fin m → X, (BadV t).card ≤ d ^ m * (N ^ q * d ^ m) := by
      calc ∑ t : Fin m → X, (BadV t).card
          ≤ ∑ _t : Fin m → X, (N ^ q * d ^ m) := Finset.sum_le_sum (fun t _ => hBadV_card t)
        _ = d ^ m * (N ^ q * d ^ m) := by
            simp [Finset.card_univ, Fintype.card_fin, d]
    have h3 : d ^ m * (N ^ q * d ^ m) = d ^ (2 * m) * N ^ q := by
      rw [show 2 * m = m + m by omega, pow_add]; ring
    have h4 : (Finset.univ : Finset (Fin (L * q) → X)).card = d ^ (L * q) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    omega
  have hne : (Finset.univ \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin (L * q) → X)) ⊆ AllBad :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hAllBad_lt)
  obtain ⟨V, hV⟩ := hne
  rw [Finset.mem_sdiff] at hV
  refine ⟨u₀, List.ofFn V, hu₀, fun t => ?_⟩
  have hnotbad : V ∉ BadV t := fun hmem =>
    hV.2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hmem⟩)
  simp only [BadV, BadOut, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_ne_iff] at hnotbad
  obtain ⟨b, hb⟩ := hnotbad
  rw [← huVec, ← hb, ← hemitVec_ofFn t V]
  exact blockOf_infix (emitVec t V) b

/-- Equation (2): attainment `∃ U, |im H_{U,n}| = k^n` for every `n : ℕ`. -/
private lemma exists_word_card_image_eq :
    ∀ n : ℕ, ∃ U : List X,
      (Finset.univ.image (fun x : Fin n → X => (exchange r n x U).2)).card = (minRank r) ^ n
  | 0 => ⟨[], by
      have : Finset.univ.image (fun x : Fin 0 → X => (exchange r 0 x []).2) = Finset.univ := by
        ext y; simp [exchange_nil]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero]⟩
  | m + 1 => by
    by_cases hkd : minRank r = Fintype.card X
    · refine ⟨[], ?_⟩
      have : Finset.univ.image (fun x : Fin (m + 1) → X => (exchange r (m + 1) x []).2) =
          Finset.univ := by
        ext y; simp [exchange_nil]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hkd]
    · have hkt : minRank r < Fintype.card X := lt_of_le_of_ne (minRank_le_card r) hkd
      obtain ⟨Um, hUm⟩ := exists_word_card_image_eq m
      obtain ⟨u₀, V, hu₀, hhit⟩ := exists_word_hitting_minRank r hkt m
      refine ⟨Um ++ V, le_antisymm ?_ (minRank_pow_le_card_image r (m + 1) (Um ++ V))⟩
      set S := Finset.univ.image (fun t : Fin m → X => (exchange r m t Um).2)
      let fiber (t' : Fin m → X) : Finset (Fin (m + 1) → X) :=
        (Finset.univ.image (gWord r (exchange r m t' V).1)).image
          (fun a => Fin.cons a (exchange r m t' V).2)
      have hsub : Finset.univ.image (fun x : Fin (m + 1) → X => (exchange r (m + 1) x (Um ++ V)).2) ⊆
          S.biUnion fiber := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨x, rfl⟩ := hy
        have hx : x = Fin.cons (x 0) (fun i : Fin m => x i.succ) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [exchange_append]
        dsimp only
        rw [hx, exchange_cons_snd, exchange_cons_snd]
        refine Finset.mem_biUnion.mpr ⟨(exchange r m (fun i => x i.succ) Um).2, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨fun i => x i.succ, Finset.mem_univ _, rfl⟩
        · simp only [fiber, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨_, ⟨gWord r (exchange r m (fun i => x i.succ) Um).1 (x 0), rfl⟩, rfl⟩
      have hfiber_card : ∀ t' ∈ S, (fiber t').card ≤ minRank r := by
        intro t' _
        have hrank : wordRank r (exchange r m t' V).1 ≤ minRank r := by
          rw [← hu₀]
          exact wordRank_infix_le r (hhit t')
        exact le_trans Finset.card_image_le hrank
      calc (Finset.univ.image (fun x : Fin (m + 1) → X => (exchange r (m + 1) x (Um ++ V)).2)).card
          ≤ (S.biUnion fiber).card := Finset.card_le_card hsub
        _ ≤ ∑ t' ∈ S, (fiber t').card := Finset.card_biUnion_le
        _ ≤ ∑ _t' ∈ S, minRank r := Finset.sum_le_sum hfiber_card
        _ = S.card * minRank r := by simp
        _ = (minRank r) ^ (m + 1) := by rw [hUm, pow_succ]

/-- Any word `V` attaining `|im H_{V, n+1}| = k^(n+1)` has `wordRank r V = k`. -/
private lemma wordRank_eq_minRank_of_attaining {n : ℕ} {V : List X}
    (hV : (Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x V).2)).card =
      (minRank r) ^ (n + 1)) :
    wordRank r V = minRank r := by
  apply le_antisymm _ (minRank_le r V)
  set S := Finset.univ.image (gWord r V)
  set T := Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x V).2)
  have hfiber : ∀ s ∈ S,
      (minRank r) ^ n ≤ (T.filter (fun y => y (Fin.last n) = s)).card := by
    intro s hs
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨a, rfl⟩ := hs
    set V' := (exchange r 1 (fun _ => a) V).1
    let emb : (Fin n → X) → (Fin (n + 1) → X) := fun z => Fin.snoc z (gWord r V a)
    have hemb_inj : Function.Injective emb := fun z₁ z₂ h => by
      funext i
      have := congrArg (fun f => f i.castSucc) h
      simpa [emb] using this
    have hsub : (Finset.univ.image (fun x' : Fin n → X => (exchange r n x' V').2)).image emb ⊆
        T.filter (fun y => y (Fin.last n) = gWord r V a) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨z, ⟨x', rfl⟩, rfl⟩ := hy
      refine Finset.mem_filter.mpr ⟨?_, by simp [emb]⟩
      simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨Fin.snoc x' a, by simp [exchange_snoc, V', emb]⟩
    calc (minRank r) ^ n
        ≤ (Finset.univ.image (fun x' : Fin n → X => (exchange r n x' V').2)).card :=
          minRank_pow_le_card_image r n V'
      _ = ((Finset.univ.image (fun x' : Fin n → X => (exchange r n x' V').2)).image emb).card :=
          (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ (T.filter (fun y => y (Fin.last n) = gWord r V a)).card := Finset.card_le_card hsub
  have hsum : S.card * (minRank r) ^ n ≤ T.card := by
    have h1 : S.card * (minRank r) ^ n ≤
        ∑ s ∈ S, (T.filter (fun y => y (Fin.last n) = s)).card := by
      calc S.card * (minRank r) ^ n
          = ∑ _s ∈ S, (minRank r) ^ n := by simp
        _ ≤ ∑ s ∈ S, (T.filter (fun y => y (Fin.last n) = s)).card := Finset.sum_le_sum hfiber
    have h2 : ∑ s ∈ S, (T.filter (fun y => y (Fin.last n) = s)).card ≤ T.card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hy
        obtain ⟨_, _, hyT, _⟩ := hy
        exact hyT
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun y hy₁ hy₂ => by
          rw [Finset.mem_filter] at hy₁ hy₂
          exact hne (hy₁.2.symm.trans hy₂.2)
    exact le_trans h1 h2
  have hkpos : 0 < (minRank r) ^ n := pow_pos (minRank_pos r) n
  have hle : wordRank r V * (minRank r) ^ n ≤ minRank r * (minRank r) ^ n := by
    rw [pow_succ'] at hV
    simpa [wordRank, S, T, hV] using hsum
  exact Nat.le_of_mul_le_mul_right hle hkpos

/-- On `im H_{V, n+1}` for an attaining word `V`, `J_{n+1}` is injective. -/
private lemma J_injOn_image_attaining (hr : IsYBE r) {n : ℕ} {V : List X}
    (hV : (Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x V).2)).card =
      (minRank r) ^ (n + 1)) :
    Set.InjOn (J r (n + 1))
      (Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x V).2) :
        Set (Fin (n + 1) → X)) := by
  have hrankV : wordRank r V = minRank r := wordRank_eq_minRank_of_attaining r hV
  set A := Finset.univ.image (fun x : Fin (n + 1) → X => (exchange r (n + 1) x V).2)
  set W := Finset.univ.image (gWord r V)
  set WN := Fintype.piFinset (fun _ : Fin (n + 1) => W)
  have hW_card : W.card = minRank r := hrankV
  have hWN_card : WN.card = (minRank r) ^ (n + 1) := by
    simp [WN, Fintype.card_piFinset, hW_card]
  have hsurj : WN ⊆ A.image (J r (n + 1)) := by
    intro v hv
    rw [Fintype.mem_piFinset] at hv
    obtain ⟨x, hx⟩ := surj_gWord_J r hrankV (n + 1) v hv
    refine Finset.mem_image.mpr ⟨(exchange r (n + 1) x V).2,
      Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [J_exchange r hr x V]
    funext i
    exact hx i
  have hcard_le : A.card ≤ (A.image (J r (n + 1))).card := by
    calc A.card = WN.card := by rw [hV, hWN_card]
      _ ≤ (A.image (J r (n + 1))).card := Finset.card_le_card hsurj
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hcard_le)

/-- Orbitwise injectivity of `J_n`: if `y = act r n w x` and `J_n y = J_n x`, then `y = x`. -/
private lemma J_orbit_injective (hr : IsYBE r) :
    ∀ {n : ℕ} (w : List (ℕ × Bool)) (x : Fin n → X),
      J r n (act r n w x) = J r n x → act r n w x = x
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | n + 1, w, x, hJ => by
    obtain ⟨V, hV⟩ := exists_word_card_image_eq r (n + 1)
    have hinj := J_injOn_image_attaining r hr hV
    have hJH : J r (n + 1) (exchange r (n + 1) (act r (n + 1) w x) V).2 =
        J r (n + 1) (exchange r (n + 1) x V).2 := by
      rw [J_exchange r hr, J_exchange r hr, hJ]
    have hH : (exchange r (n + 1) (act r (n + 1) w x) V).2 =
        (exchange r (n + 1) x V).2 :=
      hinj (Finset.mem_image.mpr ⟨act r (n + 1) w x, Finset.mem_univ _, rfl⟩)
           (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) hJH
    have hO : (exchange r (n + 1) (act r (n + 1) w x) V).1 =
        (exchange r (n + 1) x V).1 := by
      simpa using congrArg Prod.fst (exchange_act r hr w x V)
    exact (exchange_injective r (n + 1) rfl rfl (Prod.ext hO hH)).1

/-- Orbitwise injectivity of `K_n = gWord U ∘ J_n` for any word `U`. -/
private lemma K_orbit_injective (hr : IsYBE r) (U : List X) {n : ℕ} (w : List (ℕ × Bool))
    (x : Fin n → X)
    (hK : (fun i => gWord r U (J r n (act r n w x) i)) = (fun i => gWord r U (J r n x i))) :
    act r n w x = x := by
  have hact_snd : (exchange r n (act r n w x) U).2 = act r n w (exchange r n x U).2 := by
    simpa using congrArg Prod.snd (exchange_act r hr w x U)
  have hJ : J r n (act r n w (exchange r n x U).2) = J r n (exchange r n x U).2 := by
    rw [← hact_snd, J_exchange r hr, J_exchange r hr, hK]
  have hH : (exchange r n (act r n w x) U).2 = (exchange r n x U).2 := by
    rw [hact_snd]
    exact J_orbit_injective r hr w (exchange r n x U).2 hJ
  have hO : (exchange r n (act r n w x) U).1 = (exchange r n x U).1 := by
    simpa using congrArg Prod.fst (exchange_act r hr w x U)
  exact (exchange_injective r n rfl rfl (Prod.ext hO hH)).1

/-- Nonempty case of `OMA.S_mo_509988.main`: construct the finite left rack `(W, op)` and verify
all rack axioms and braid-kernel inclusion. -/
private theorem main_nonempty (hr : IsYBE r) :
    ∃ (Y : Type) (_ : Finite Y) (op : Y → Y → Y) (h : ∀ a, Function.Bijective (op a)),
      (∀ a b c : Y, op a (op b c) = op (op a b) (op a c)) ∧
      ∀ (n : ℕ) (w : List (ℕ × Bool)),
        (∀ y : Fin n → Y, act (rackR op h) n w y = y) → ∀ x : Fin n → X, act r n w x = x := by
  obtain ⟨U, hU⟩ := exists_word_card_image_eq r 2
  have hrankU : wordRank r U = minRank r := wordRank_eq_minRank_of_attaining r hU
  let Wset : Finset X := Finset.univ.image (gWord r U)
  let W : Type := { z : X // z ∈ Wset }
  let hW (a : X) : W := ⟨gWord r U a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  let K (n : ℕ) (x : Fin n → X) : Fin n → W := fun i => hW (J r n x i)
  have hK_surj : ∀ n : ℕ, Function.Surjective (K n) := by
    intro n y
    obtain ⟨x, hx⟩ := surj_gWord_J r hrankU n (fun i => (y i).1) (fun i => (y i).2)
    exact ⟨x, funext fun i => Subtype.ext (hx i)⟩
  -- Bijectivity of `J 2` on `A = im H_{U,2}`
  set A := Finset.univ.image (fun x : Fin 2 → X => (exchange r 2 x U).2)
  have hJ2_inj : Set.InjOn (J r 2) (A : Set (Fin 2 → X)) := J_injOn_image_attaining r hr hU
  -- Helper: converting between `X × X` and `Fin 2 → X`
  let toFin2 {α : Type} (p : α × α) : Fin 2 → α := Fin.cons p.1 (Fin.cons p.2 Fin.elim0)
  have hstep2_toFin2 : ∀ (a b : X),
      step r 2 (0, true) (toFin2 (a, b)) = toFin2 (r (a, b)) := fun a b =>
    step_cons_zero r a b Fin.elim0
  -- For any `t : List X` and `z ∈ X × X`, `J 2 (H_{t++U, 2} (toFin2 z))` lies in `J 2 '' A`
  -- Define `s : W × W → W × W` using `hK_surj 2`
  have hs_welldef : ∀ (x₁ x₂ : Fin 2 → X),
      K 2 x₁ = K 2 x₂ → K 2 (step r 2 (0, true) x₁) = K 2 (step r 2 (0, true) x₂) := by
    intro x₁ x₂ hKeq
    have h1 : J r 2 (exchange r 2 x₁ U).2 = J r 2 (exchange r 2 x₂ U).2 := by
      rw [J_exchange r hr, J_exchange r hr]
      funext i
      exact congrArg Subtype.val (congrFun hKeq i)
    have hH : (exchange r 2 x₁ U).2 = (exchange r 2 x₂ U).2 :=
      hJ2_inj (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
              (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, rfl⟩) h1
    funext i
    apply Subtype.ext
    change gWord r U (J r 2 (step r 2 (0, true) x₁) i) =
      gWord r U (J r 2 (step r 2 (0, true) x₂) i)
    have ha := congrFun (J_exchange r hr (step r 2 (0, true) x₁) U) i
    have hb := congrFun (J_exchange r hr (step r 2 (0, true) x₂) U) i
    have hstep1 : (exchange r 2 (step r 2 (0, true) x₁) U).2 =
        step r 2 (0, true) (exchange r 2 x₁ U).2 := by
      simpa using congrArg Prod.snd (exchange_step r hr (0, true) x₁ U)
    have hstep2 : (exchange r 2 (step r 2 (0, true) x₂) U).2 =
        step r 2 (0, true) (exchange r 2 x₂ U).2 := by
      simpa using congrArg Prod.snd (exchange_step r hr (0, true) x₂ U)
    rw [← ha, ← hb, hstep1, hstep2, hH]
  -- Define `s` on `W × W` by choosing a `K 2`-preimage
  let pick (p : W × W) : Fin 2 → X := Classical.choose (hK_surj 2 (toFin2 p))
  have hpick : ∀ p : W × W, K 2 (pick p) = toFin2 p :=
    fun p => Classical.choose_spec (hK_surj 2 (toFin2 p))
  let sFun (p : W × W) : W × W :=
    let y := K 2 (step r 2 (0, true) (pick p))
    (y 0, y 1)
  have hsFun_K2 : ∀ x : Fin 2 → X,
      sFun (K 2 x 0, K 2 x 1) = (K 2 (step r 2 (0, true) x) 0, K 2 (step r 2 (0, true) x) 1) := by
    intro x
    have hEq : K 2 (pick (K 2 x 0, K 2 x 1)) = K 2 x := by
      rw [hpick]
      funext i; fin_cases i <;> rfl
    have hstep := hs_welldef _ _ hEq
    dsimp only [sFun]
    rw [hstep]
  -- `sFun` is bijective: construct explicit inverse using `step r 2 (0, false)`
  have hsFun_inv_welldef : ∀ (x₁ x₂ : Fin 2 → X),
      K 2 x₁ = K 2 x₂ → K 2 (step r 2 (0, false) x₁) = K 2 (step r 2 (0, false) x₂) := by
    intro x₁ x₂ hKeq
    have h1 : J r 2 (exchange r 2 x₁ U).2 = J r 2 (exchange r 2 x₂ U).2 := by
      rw [J_exchange r hr, J_exchange r hr]
      funext i
      exact congrArg Subtype.val (congrFun hKeq i)
    have hH : (exchange r 2 x₁ U).2 = (exchange r 2 x₂ U).2 :=
      hJ2_inj (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
              (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, rfl⟩) h1
    funext i
    apply Subtype.ext
    change gWord r U (J r 2 (step r 2 (0, false) x₁) i) =
      gWord r U (J r 2 (step r 2 (0, false) x₂) i)
    have ha := congrFun (J_exchange r hr (step r 2 (0, false) x₁) U) i
    have hb := congrFun (J_exchange r hr (step r 2 (0, false) x₂) U) i
    have hstep1 : (exchange r 2 (step r 2 (0, false) x₁) U).2 =
        step r 2 (0, false) (exchange r 2 x₁ U).2 := by
      simpa using congrArg Prod.snd (exchange_step r hr (0, false) x₁ U)
    have hstep2 : (exchange r 2 (step r 2 (0, false) x₂) U).2 =
        step r 2 (0, false) (exchange r 2 x₂ U).2 := by
      simpa using congrArg Prod.snd (exchange_step r hr (0, false) x₂ U)
    rw [← ha, ← hb, hstep1, hstep2, hH]
  let sInv (p : W × W) : W × W :=
    let y := K 2 (step r 2 (0, false) (pick p))
    (y 0, y 1)
  have hsFun_sInv : ∀ p : W × W, sFun (sInv p) = p := by
    intro p
    dsimp only [sInv]
    rw [hsFun_K2 (step r 2 (0, false) (pick p)), step_true_false, hpick]
    exact Prod.ext rfl rfl
  have hsInv_sFun : ∀ p : W × W, sInv (sFun p) = p := by
    intro p
    dsimp only [sFun, sInv]
    have hEq : K 2 (pick (K 2 (step r 2 (0, true) (pick p)) 0,
        K 2 (step r 2 (0, true) (pick p)) 1)) = K 2 (step r 2 (0, true) (pick p)) := by
      rw [hpick]; funext i; fin_cases i <;> rfl
    rw [hsFun_inv_welldef _ _ hEq, step_false_true, hpick]
    exact Prod.ext rfl rfl
  -- Second coordinate of `sFun (u, v)` is `u`
  have hsFun_snd : ∀ p : W × W, (sFun p).2 = p.1 := by
    intro p
    set x := pick p
    have hx : x = toFin2 (x 0, x 1) := by
      funext i; fin_cases i <;> rfl
    have hp1 : p.1 = K 2 x 0 := by
      simpa [toFin2] using (congrFun (hpick p) 0).symm
    have hs2 : (sFun p).2 = K 2 (step r 2 (0, true) x) 1 := rfl
    rw [hs2, hp1, hx, hstep2_toFin2]
    apply Subtype.ext
    simp [K, hW, J, toFin2, gWord_cons, gWord_nil, gMap]
  -- Define the rack operation `op u v = (sFun (u, v)).1` and prove bijectivity of `op u`
  let op : W → W → W := fun u v => (sFun (u, v)).1
  have hop_bij : ∀ u : W, Function.Bijective (op u) := by
    intro u
    constructor
    · intro v₁ v₂ hv
      have hpair : sFun (u, v₁) = sFun (u, v₂) :=
        Prod.ext hv ((hsFun_snd (u, v₁)).trans (hsFun_snd (u, v₂)).symm)
      have := congrArg sInv hpair
      rw [hsInv_sFun, hsInv_sFun] at this
      exact congrArg Prod.snd this
    · intro w
      refine ⟨(sInv (w, u)).2, ?_⟩
      have h1 : (sInv (w, u)).1 = u := by
        have := hsFun_snd (sInv (w, u))
        rw [hsFun_sInv] at this
        exact this.symm
      have h2 : sFun (u, (sInv (w, u)).2) = (w, u) := by
        have hp : (u, (sInv (w, u)).2) = sInv (w, u) := Prod.ext h1.symm rfl
        rw [hp, hsFun_sInv]
      exact congrArg Prod.fst h2
  have hrackR_eq : ∀ p : W × W, rackR op hop_bij p = sFun p := by
    intro ⟨u, v⟩
    apply Prod.ext
    · rfl
    · exact (hsFun_snd (u, v)).symm
  -- Equation (3): for any word `t : List X` and `x : Fin 2 → X`,
  -- `(h ∘ gWord t)^2 ∘ J 2` intertwines `step r 2 (0, true)` and `sFun`
  have heq3 : ∀ (t : List X) (x : Fin 2 → X),
      let z := (exchange r 2 x t).2
      (hW (gWord r t (J r 2 (step r 2 (0, true) x) 0)),
       hW (gWord r t (J r 2 (step r 2 (0, true) x) 1))) =
      sFun (hW (gWord r t (J r 2 x 0)), hW (gWord r t (J r 2 x 1))) := by
    intro t x
    dsimp only
    have hK_z : ∀ y : Fin 2 → X,
        (hW (gWord r t (J r 2 y 0)), hW (gWord r t (J r 2 y 1))) =
          (K 2 (exchange r 2 y t).2 0, K 2 (exchange r 2 y t).2 1) := by
      intro y
      apply Prod.ext <;>
        (apply Subtype.ext; change gWord r U (gWord r t _) = gWord r U (J r 2 (exchange r 2 y t).2 _);
         rw [J_exchange r hr y t])
    have hstep_t : (exchange r 2 (step r 2 (0, true) x) t).2 =
        step r 2 (0, true) (exchange r 2 x t).2 := by
      simpa using congrArg Prod.snd (exchange_step r hr (0, true) x t)
    rw [hK_z (step r 2 (0, true) x), hK_z x, hstep_t, hsFun_K2 (exchange r 2 x t).2]
  -- Intertwining `K n (step r n (i, true) x) = step (rackR op hop_bij) n (i, true) (K n x)`
  have hK_step_true : ∀ {n : ℕ} (i : ℕ) (x : Fin n → X),
      K n (step r n (i, true) x) = step (rackR op hop_bij) n (i, true) (K n x) := by
    intro n
    induction n with
    | zero => intro i x; funext k; exact Fin.elim0 k
    | succ m ih =>
      cases m with
      | zero =>
        intro i x
        have h : ¬ (i + 1 < 1) := by omega
        rw [step_of_ge r (i, true) h, step_of_ge (rackR op hop_bij) (i, true) h]
      | succ m =>
        intro i x
        cases i with
        | zero =>
          have hx : x = Fin.cons (x 0) (Fin.cons (x 1) (fun k : Fin m => x k.succ.succ)) := by
            funext k; refine Fin.cases rfl (fun k' => Fin.cases rfl (fun k'' => rfl) k') k
          set t := fun k : Fin m => x k.succ.succ
          set tw := List.ofFn t
          have hKx : K (m + 2) x =
              Fin.cons (K (m + 2) x 0) (Fin.cons (K (m + 2) x 1) (K m t)) := by
            funext k
            refine Fin.cases rfl (fun k' => Fin.cases rfl (fun k'' => ?_) k') k
            rw [hx]; rfl
          rw [hKx, step_cons_zero (rackR op hop_bij)]
          conv_lhs => rw [hx, step_cons_zero r]
          have h0 : K (m + 2) x 0 = hW (gWord r tw (J r 2 (toFin2 (x 0, x 1)) 0)) := by
            rw [hx]; apply Subtype.ext
            simp [K, hW, J, toFin2, tw, gWord_cons, gWord_nil]
          have h1 : K (m + 2) x 1 = hW (gWord r tw (J r 2 (toFin2 (x 0, x 1)) 1)) := by
            rw [hx]; apply Subtype.ext
            simp [K, hW, J, toFin2, tw, gWord_nil]
          have h0' : K (m + 2) (Fin.cons (r (x 0, x 1)).1 (Fin.cons (r (x 0, x 1)).2 t)) 0 =
              hW (gWord r tw (J r 2 (step r 2 (0, true) (toFin2 (x 0, x 1))) 0)) := by
            rw [hstep2_toFin2]; apply Subtype.ext
            simp [K, hW, J, toFin2, tw, gWord_cons, gWord_nil]
          have h1' : K (m + 2) (Fin.cons (r (x 0, x 1)).1 (Fin.cons (r (x 0, x 1)).2 t)) 1 =
              hW (gWord r tw (J r 2 (step r 2 (0, true) (toFin2 (x 0, x 1))) 1)) := by
            rw [hstep2_toFin2]; apply Subtype.ext
            simp [K, hW, J, toFin2, tw, gWord_nil]
          have heq := heq3 tw (toFin2 (x 0, x 1))
          rw [hrackR_eq]
          funext k
          refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun k'' => ?_) k') k
          · simp only [Fin.cons_zero]
            rw [h0', h0, h1]
            exact congrArg Prod.fst heq
          · simp only [Fin.cons_succ, Fin.cons_zero]
            have h1eq : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 := rfl
            rw [h1eq, h1', h0, h1]
            exact congrArg Prod.snd heq
          · rfl
        | succ i' =>
          have hx : x = Fin.cons (x 0) (fun k : Fin (m + 1) => x k.succ) := by
            funext k; refine Fin.cases rfl (fun _ => rfl) k
          set tail := fun k : Fin (m + 1) => x k.succ
          have hKx : K (m + 2) x = Fin.cons (K (m + 2) x 0) (K (m + 1) tail) := by
            funext k; refine Fin.cases rfl (fun k' => by rw [hx]; rfl) k
          rw [hKx, step_cons_succ (rackR op hop_bij)]
          conv_lhs => rw [hx, step_cons_succ r]
          funext k
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp only [Fin.cons_zero]
            rw [hx]; apply Subtype.ext
            simp only [K, hW, J_cons, Fin.cons_zero]
            rw [gWord_ofFn_step_true r hr i' tail (x 0)]
          · simp only [Fin.cons_succ]
            have hstep := congrFun (ih i' tail) k'
            simpa [K, J_cons] using hstep
  -- Intertwining for all letters `g : ℕ × Bool` and all braid words `w`
  have hK_step : ∀ {n : ℕ} (g : ℕ × Bool) (x : Fin n → X),
      K n (step r n g x) = step (rackR op hop_bij) n g (K n x) := by
    intro n g x
    rcases g with ⟨i, _ | _⟩
    · have h := hK_step_true i (step r n (i, false) x)
      rw [step_true_false] at h
      rw [h, step_false_true]
    · exact hK_step_true i x
  have hK_act : ∀ {n : ℕ} (w : List (ℕ × Bool)) (x : Fin n → X),
      K n (act r n w x) = act (rackR op hop_bij) n w (K n x) := by
    intro n w x
    induction w with
    | nil => rfl
    | cons g w ih =>
      change K n (step r n g (act r n w x)) =
        step (rackR op hop_bij) n g (act (rackR op hop_bij) n w (K n x))
      rw [hK_step g, ih]
  -- Left-distributivity from surjectivity of `K 3` and `IsYBE r`
  have hdist : ∀ a b c : W, op a (op b c) = op (op a b) (op a c) := by
    intro a b c
    let y : Fin 3 → W := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))
    obtain ⟨x, hx⟩ := hK_surj 3 y
    have hact_eq : act r 3 [(1, true), (0, true), (1, true)] x =
        act r 3 [(0, true), (1, true), (0, true)] x := by
      have hx' : x = Fin.cons (x 0) (Fin.cons (x 1) (Fin.cons (x 2) Fin.elim0)) := by
        funext k
        refine Fin.cases rfl
          (fun k' => Fin.cases rfl (fun k'' => Fin.cases rfl (fun k''' => Fin.elim0 k''') k'') k') k
      rw [hx']
      simp only [act, List.foldr_cons, List.foldr_nil, step_cons_succ, step_cons_zero]
      have hy := hr (x 0) (x 1) (x 2)
      have hy1 := congrArg Prod.fst hy
      have hy2 := congrArg (fun t => t.2.1) hy
      have hy3 := congrArg (fun t => t.2.2) hy
      dsimp only at hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    have hK_eq : act (rackR op hop_bij) 3 [(1, true), (0, true), (1, true)] y =
        act (rackR op hop_bij) 3 [(0, true), (1, true), (0, true)] y := by
      rw [← hx, ← hK_act, ← hK_act, hact_eq]
    have h0 := congrFun hK_eq 0
    simp only [y, act, List.foldr_cons, List.foldr_nil, step_cons_succ, step_cons_zero,
      Fin.cons_zero] at h0
    exact h0
  -- Assemble the finite left rack `(W, op)` and kernel inclusion
  refine ⟨W, inferInstance, op, hop_bij, hdist, fun n w hw x => ?_⟩
  have hKeq : K n (act r n w x) = K n x := by
    rw [hK_act, hw (K n x)]
  exact K_orbit_injective r hr U w x (funext fun i => congrArg Subtype.val (congrFun hKeq i))

end MinRankAndRack

end MO509988Proof

theorem OMA.solution : type_of% @OMA.S_mo_509988.main := by
  intro X hFin r hr
  classical
  by_cases hne : Nonempty X
  · let _ : Fintype X := Fintype.ofFinite X
    exact MO509988Proof.main_nonempty r hr
  · refine ⟨PEmpty, inferInstance, fun a _ => a.elim, fun a => a.elim, fun a => a.elim, ?_⟩
    intro n w _ x
    cases n with
    | zero => exact funext fun i => Fin.elim0 i
    | succ m => exact False.elim (hne ⟨x 0⟩)
