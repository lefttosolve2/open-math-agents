import OMAStatements.S_oeis_a327332

/-
Disproof: the two toothpick automata differ at stage 2^7 = 128, where
a327332 128 = 7277 and a327330 128 = 7273 (both agree at 1, 2, 4, ..., 64).
The automaton is replayed by a faster model (occupied and free sets kept as
bit sets of a box of side 281), proved to agree with run stage by stage,
and the fast model is evaluated by the kernel.
-/

namespace OMA.P327332

open OMA.S_oeis_a327332

abbrev Pt := ℤ × ℤ

def inBox (p : Pt) : Bool :=
  decide (-140 ≤ p.1) && decide (p.1 ≤ 140) && decide (-140 ≤ p.2) && decide (p.2 ≤ 140)

def enc (p : Pt) : ℕ := (p.1 + 140).toNat * 281 + (p.2 + 140).toNat

def memb (B : ℕ) (p : Pt) : Bool := inBox p && B.testBit (enc p)

theorem enc_inj {p q : Pt} (hp : inBox p = true) (hq : inBox q = true) (h : enc p = enc q) :
    p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  simp only [enc] at h
  have h1 : ((a + 140).toNat : ℤ) = a + 140 := Int.toNat_of_nonneg (by omega)
  have h2 : ((b + 140).toNat : ℤ) = b + 140 := Int.toNat_of_nonneg (by omega)
  have h3 : ((c + 140).toNat : ℤ) = c + 140 := Int.toNat_of_nonneg (by omega)
  have h4 : ((d + 140).toNat : ℤ) = d + 140 := Int.toNat_of_nonneg (by omega)
  have h' : (((a + 140).toNat * 281 + (b + 140).toNat : ℕ) : ℤ) =
      (((c + 140).toNat * 281 + (d + 140).toNat : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  rw [h1, h2, h3, h4] at h'
  have hac : a = c := by omega
  have hbd : b = d := by omega
  rw [hac, hbd]

theorem memb_or {B : ℕ} {q : Pt} (hq : inBox q = true) (p : Pt) :
    memb (B ||| 2 ^ enc q) p = true ↔ memb B p = true ∨ p = q := by
  unfold memb
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hp : inBox p = true
  · simp only [hp, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (enc_inj hp hq h.symm)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h])
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_and, Bool.false_eq_true, false_or, false_iff]
    intro h
    subst h
    simp [hq] at hp

def addAll (L : List Pt) (B : ℕ) : ℕ := L.foldl (fun B q => B ||| 2 ^ enc q) B

theorem memb_addAll (L : List Pt) : ∀ (B : ℕ), (∀ q ∈ L, inBox q = true) → ∀ p,
    (memb (addAll L B) p = true ↔ memb B p = true ∨ p ∈ L) := by
  induction L with
  | nil => intro B _ p; simp [addAll]
  | cons q L ih =>
    intro B hL p
    have hq : inBox q = true := hL q (by simp)
    have hL' : ∀ r ∈ L, inBox r = true := fun r hr => hL r (by simp [hr])
    show memb (addAll L (B ||| 2 ^ enc q)) p = true ↔ _
    rw [ih _ hL' p, memb_or hq p, List.mem_cons]
    tauto

def dd : List Pt → ℕ → List Pt → List Pt × ℕ
  | [], seen, acc => (acc, seen)
  | p :: ps, seen, acc =>
    if memb seen p then dd ps seen acc else dd ps (seen ||| 2 ^ enc p) (p :: acc)

theorem dd_spec (ps : List Pt) : ∀ (seen : ℕ) (acc : List Pt), (∀ q ∈ ps, inBox q = true) →
    acc.Nodup → (∀ q, memb seen q = true ↔ q ∈ acc) →
    (dd ps seen acc).1.Nodup ∧ (∀ q, memb (dd ps seen acc).2 q = true ↔ q ∈ (dd ps seen acc).1) ∧
      (∀ q, q ∈ (dd ps seen acc).1 ↔ q ∈ acc ∨ q ∈ ps) := by
  induction ps with
  | nil =>
    intro seen acc _ hacc hseen
    show acc.Nodup ∧ (∀ q, memb seen q = true ↔ q ∈ acc) ∧ (∀ q, q ∈ acc ↔ q ∈ acc ∨ q ∈ [])
    exact ⟨hacc, hseen, fun q => by simp⟩
  | cons p ps ih =>
    intro seen acc hps hacc hseen
    have hp : inBox p = true := hps p (by simp)
    have hps' : ∀ r ∈ ps, inBox r = true := fun r hr => hps r (by simp [hr])
    by_cases h : memb seen p = true
    · have e : dd (p :: ps) seen acc = dd ps seen acc := by simp [dd, h]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih seen acc hps' hacc hseen
      refine ⟨h1, h2, fun q => ?_⟩
      rw [h3 q, List.mem_cons]
      have hpa : p ∈ acc := (hseen p).1 h
      constructor
      · rintro (h' | h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · rintro (h' | h' | h')
        · exact Or.inl h'
        · subst h'; exact Or.inl hpa
        · exact Or.inr h'
    · have e : dd (p :: ps) seen acc = dd ps (seen ||| 2 ^ enc p) (p :: acc) := by simp [dd, h]
      rw [e]
      have hpa : p ∉ acc := fun hm => h ((hseen p).2 hm)
      have hacc' : (p :: acc).Nodup := List.nodup_cons.2 ⟨hpa, hacc⟩
      have hseen' : ∀ q, memb (seen ||| 2 ^ enc p) q = true ↔ q ∈ p :: acc := by
        intro q
        rw [memb_or hp q, hseen q, List.mem_cons]
        tauto
      obtain ⟨h1, h2, h3⟩ := ih _ _ hps' hacc' hseen'
      refine ⟨h1, h2, fun q => ?_⟩
      rw [h3 q, List.mem_cons, List.mem_cons]
      tauto

def endL : ToothpickKind → Pt → List Pt
  | .I, c => [(c.1, c.2 + 1), (c.1, c.2 - 1)]
  | .V, c => [(c.1 - 1, c.2), (c.1 + 1, c.2 - 1)]

theorem mem_endL (k : ToothpickKind) (c p : Pt) : p ∈ endpoints k c ↔ p ∈ endL k c := by
  cases k <;> simp [endpoints, endL]

def pre : ToothpickKind → Pt → Pt × Pt
  | .I, p => ((p.1, p.2 - 1), (p.1, p.2 + 1))
  | .V, p => ((p.1 + 1, p.2), (p.1 - 1, p.2 + 1))

theorem mem_endpoints_pre (k : ToothpickKind) (c p : Pt) :
    p ∈ endpoints k c ↔ c = (pre k p).1 ∨ c = (pre k p).2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b⟩ := c
  cases k <;> simp only [endpoints, pre, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] <;> omega

theorem pre_ne (k : ToothpickKind) (p : Pt) : (pre k p).1 ≠ (pre k p).2 := by
  obtain ⟨x, y⟩ := p
  cases k <;> simp only [pre, ne_eq, Prod.mk.injEq] <;> omega

theorem card_filter_two (C : Finset Pt) (a b : Pt) (hne : a ≠ b) :
    (C.filter (fun c => c = a ∨ c = b)).card =
      (if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0) := by
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · have : C.filter (fun c => c = a ∨ c = b) = {a, b} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (h | h)
        · subst h; exact ⟨ha, Or.inl rfl⟩
        · subst h; exact ⟨hb, Or.inr rfl⟩
    rw [this, Finset.card_pair hne]
    simp [ha, hb]
  · have : C.filter (fun c => c = a ∨ c = b) = {a} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h | h⟩
        · exact h
        · subst h; exact absurd h1 hb
      · rintro rfl; exact ⟨ha, Or.inl rfl⟩
    rw [this, Finset.card_singleton]
    simp [ha, hb]
  · have : C.filter (fun c => c = a ∨ c = b) = {b} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h | h⟩
        · subst h; exact absurd h1 ha
        · exact h
      · rintro rfl; exact ⟨hb, Or.inr rfl⟩
    rw [this, Finset.card_singleton]
    simp [ha, hb]
  · have : C.filter (fun c => c = a ∨ c = b) = ∅ := by
      ext c
      constructor
      · intro h
        rw [Finset.mem_filter] at h
        rcases h with ⟨h1, h | h⟩
        · subst h; exact absurd h1 ha
        · subst h; exact absurd h1 hb
      · intro h; simp at h
    rw [this, Finset.card_empty]
    simp [ha, hb]

theorem card_filter_pre (k : ToothpickKind) (C : Finset Pt) (p : Pt) :
    (C.filter (fun c => p ∈ endpoints k c)).card =
      (if (pre k p).1 ∈ C then 1 else 0) + (if (pre k p).2 ∈ C then 1 else 0) := by
  have e : C.filter (fun c => p ∈ endpoints k c) =
      C.filter (fun c => c = (pre k p).1 ∨ c = (pre k p).2) :=
    Finset.filter_congr (fun c _ => mem_endpoints_pre k c p)
  rw [e]
  exact card_filter_two C _ _ (pre_ne k p)

def EL (k : ToothpickKind) (F : List Pt) : List Pt := F.flatMap (endL k)

def good (k : ToothpickKind) (O Fb : ℕ) (p : Pt) : Bool :=
  !memb O p && !memb Fb p &&
    ((if memb Fb (pre k p).1 then 1 else 0) + (if memb Fb (pre k p).2 then 1 else 0) == 1)

structure FS where
  O : ℕ
  F : List Pt
  Fb : ℕ
  c : ℕ

def mkFS (O : ℕ) (r : List Pt × ℕ) (c : ℕ) : FS := ⟨O, r.1, r.2, c⟩

def fstepE (k : ToothpickKind) (f : FS) (E : List Pt) : Option FS :=
  if E.all inBox then
    some (mkFS (addAll (f.F ++ E) f.O) (dd (E.filter (good k f.O f.Fb)) 0 []) (f.c + f.F.length))
  else none

def fstep (k : ToothpickKind) (f : FS) : Option FS := fstepE k f (EL k f.F)

def InvC (s : State) (f : FS) : Prop :=
  (∀ p, p ∈ s.occupied ↔ memb f.O p = true) ∧ f.F.Nodup ∧
    (∀ p, memb f.Fb p = true ↔ p ∈ f.F) ∧ (∀ p ∈ f.F, inBox p = true) ∧ s.count = f.c

theorem stepC (k : ToothpickKind) (s : State) (f f' : FS) (hI : InvC s f)
    (h : fstep k f = some f') :
    InvC (step k f.F.toFinset s) f' ∧ (step k f.F.toFinset s).free = f'.F.toFinset := by
  unfold InvC at hI ⊢
  obtain ⟨hO, hFn, hFb, hFbox, hc⟩ := hI
  by_cases hall : (EL k f.F).all inBox = true
  · have h' : fstep k f = some (mkFS (addAll (f.F ++ EL k f.F) f.O)
        (dd ((EL k f.F).filter (good k f.O f.Fb)) 0 []) (f.c + f.F.length)) := by
      unfold fstep fstepE
      rw [if_pos hall]
    rw [h'] at h
    injection h with h
    subst h
    have hE : ∀ p ∈ EL k f.F, inBox p = true := List.all_eq_true.1 hall
    obtain ⟨hnd, hseen, hmem⟩ := dd_spec ((EL k f.F).filter (good k f.O f.Fb)) 0 []
      (fun q hq => hE q (List.mem_of_mem_filter hq)) List.nodup_nil (by intro q; simp [memb])
    dsimp only [mkFS]
    refine ⟨⟨?_, hnd, hseen, ?_, ?_⟩, ?_⟩
    · intro p
      have hbox : ∀ q ∈ f.F ++ EL k f.F, inBox q = true := by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hFbox q hq
        · exact hE q hq
      show p ∈ s.occupied ∪ f.F.toFinset ∪ f.F.toFinset.biUnion (endpoints k) ↔ _
      rw [memb_addAll _ _ hbox p, ← hO p]
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, List.mem_append, EL,
        List.mem_flatMap, mem_endL, or_assoc]
    · intro q hq
      rw [hmem q] at hq
      rcases hq with hq | hq
      · simp at hq
      · exact hE q (List.mem_of_mem_filter hq)
    · show s.count + f.F.toFinset.card = f.c + f.F.length
      rw [List.toFinset_card_of_nodup hFn, hc]
    · show (f.F.toFinset.biUnion (endpoints k)).filter (fun p => p ∉ s.occupied ∧
          p ∉ f.F.toFinset ∧ (f.F.toFinset.filter fun c => p ∈ endpoints k c).card = 1) = _
      ext p
      rw [List.mem_toFinset (l := (dd _ 0 []).1), hmem p, Finset.mem_filter, card_filter_pre]
      simp only [Finset.mem_biUnion, List.mem_toFinset, mem_endL,
        List.not_mem_nil, false_or, List.mem_filter, EL, List.mem_flatMap, good,
        hO, ← hFb, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.not_eq_true, and_assoc]
  · have h' : fstep k f = none := by
      unfold fstep fstepE
      rw [if_neg hall]
    rw [h'] at h
    exact absurd h (by simp)

def kindAt (start : ToothpickKind) (n : ℕ) : ToothpickKind :=
  if n % 2 = 1 then start else start.swap

def f0 : FS := ⟨0, [(0, 0)], addAll [(0, 0)] 0, 0⟩

def frun (start : ToothpickKind) : ℕ → Option FS
  | 0 => none
  | 1 => fstep start f0
  | n + 2 => (frun start (n + 1)).bind (fstep (kindAt start (n + 2)))

theorem frun_inv (start : ToothpickKind) : ∀ n f, frun start n = some f →
    InvC (run start n) f ∧ (run start n).free = f.F.toFinset := by
  intro n
  induction n with
  | zero => intro f h; simp [frun] at h
  | succ m ih =>
    intro f h
    cases m with
    | zero =>
      have h1 : fstep start f0 = some f := h
      have e : f0.F.toFinset = {((0 : ℤ), (0 : ℤ))} := by simp [f0]
      have hs : run start 1 = step start f0.F.toFinset ⟨∅, ∅, 0⟩ := by
        rw [e]; rfl
      show InvC (run start 1) f ∧ (run start 1).free = f.F.toFinset
      rw [hs]
      apply stepC start _ f0 f _ h1
      unfold InvC
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · intro p; simp [f0, memb]
      · simp [f0]
      · intro p
        have hb : ∀ q ∈ [((0 : ℤ), (0 : ℤ))], inBox q = true := by
          intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          decide
        show memb (addAll [(0, 0)] 0) p = true ↔ p ∈ [((0 : ℤ), (0 : ℤ))]
        rw [memb_addAll _ _ hb p]
        simp [memb]
      · intro p hp
        simp only [f0, List.mem_singleton] at hp
        subst hp
        decide
    | succ m' =>
      have h1 : (frun start (m' + 1)).bind (fstep (kindAt start (m' + 2))) = some f := h
      show InvC (run start (m' + 2)) f ∧ (run start (m' + 2)).free = f.F.toFinset
      cases hprev : frun start (m' + 1) with
      | none => rw [hprev] at h1; simp at h1
      | some g =>
        rw [hprev] at h1
        have h2 : fstep (kindAt start (m' + 2)) g = some f := h1
        have hg := ih g hprev
        have hr : run start (m' + 2) =
            step (kindAt start (m' + 2)) (run start (m' + 1)).free (run start (m' + 1)) := rfl
        rw [hr, hg.2]
        exact stepC _ _ g f hg.1 h2

theorem count_of (start : ToothpickKind) (N c : ℕ) (h : (frun start N).map FS.c = some c) :
    (run start N).count = c := by
  cases hf : frun start N with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨⟨_, _, _, _, hc⟩, _⟩ := frun_inv start N f hf
    rw [hc, h]

theorem aV (N c : ℕ) (h : (frun .V N).map FS.c = some c) : a327332 N = c :=
  count_of .V N c h

theorem aI (N c : ℕ) (h : (frun .I N).map FS.c = some c) : a327330 N = c :=
  count_of .I N c h

theorem countV : (frun .V 128).map FS.c = some 7277 := by decide +kernel

theorem countI : (frun .I 128).map FS.c = some 7273 := by decide +kernel

theorem a128 : a327332 128 ≠ a327330 128 := by
  rw [aV 128 7277 countV, aI 128 7273 countI]
  decide

end OMA.P327332

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327332.main) := by
  intro h
  have h7 : OMA.S_oeis_a327332.a327332 128 = OMA.S_oeis_a327332.a327330 128 := h 7
  exact OMA.P327332.a128 h7
