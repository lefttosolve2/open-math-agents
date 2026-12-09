import OMAStatements.S_mo_225204

namespace OMA.S_mo_225204
open Nat.Partrec.Code

abbrev N := Nat.Partrec.Code.const
abbrev S (x : F) : F := .comp .succ x
abbrev C (f g : F) : F := .comp (.pair .right f) g
abbrev R (f : F) : F := .comp .right f

def num : F → ℕ
  | .comp .succ x => num x + 1
  | _ => 0

def prog : F → F
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (prog f) (prog g)
  | .prec f g => .prec (prog f) (prog g)
  | .comp (.pair .right f) g => .comp (prog f) (prog g)
  | .comp .right f => .rfind' (prog f)
  | _ => .zero

def qt : F → F
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (qt f) (qt g)
  | .prec f g => .prec (qt f) (qt g)
  | .comp f g => C (qt f) (qt g)
  | .rfind' f => R (qt f)

@[simp] lemma prog_qt (f : F) : prog (qt f) = f := by
  induction f <;> simp [qt, prog, C, R, *]

@[simp] lemma inst_qt (σ : F → F) (f : F) : inst σ (qt f) = qt f := by
  induction f <;> simp [qt, inst, C, R, *]

abbrev B (t x y z : F) : F := .prec t (.pair x (.pair y z))
abbrev A := B .zero
abbrev M := B .succ
abbrev P := B .left
abbrev E := B .right
abbrev T (f : F) : F := B (.pair .zero .zero) f .zero .zero
abbrev V (n : ℕ) : F := .rfind' (N n)

def base : System :=
  [([], A .zero (V 0) (V 0)),
   ([A (V 0) (V 1) (V 2)], A (S (V 0)) (V 1) (S (V 2))),
   ([], M .zero (V 0) .zero),
   ([M (V 0) (V 1) (V 2), A (V 1) (V 2) (V 3)], M (S (V 0)) (V 1) (V 3)),
   ([A (S (V 0)) (V 2) (V 1), M (V 1) (V 1) (V 3), A (V 3) (V 0) (V 4)], P (V 0) (V 1) (V 4)),
   ([A (V 1) (V 2) (V 0), M (V 0) (V 0) (V 3), A (V 3) (V 0) (V 4), A (V 4) (V 1) (V 5)], P (V 0) (V 1) (V 5)),
   ([], E .zero (V 0) .zero),
   ([], E .succ (V 0) (S (V 0))),
   ([P (V 0) (V 1) (V 2)], E .left (V 2) (V 0)),
   ([P (V 0) (V 1) (V 2)], E .right (V 2) (V 1)),
   ([E (V 0) (V 2) (V 3), E (V 1) (V 2) (V 4), P (V 3) (V 4) (V 5)], E (.pair (V 0) (V 1)) (V 2) (V 5)),
   ([E (V 1) (V 2) (V 3), E (V 0) (V 3) (V 4)], E (C (V 0) (V 1)) (V 2) (V 4)),
   ([P (V 2) .zero (V 3), E (V 0) (V 2) (V 4)], E (.prec (V 0) (V 1)) (V 3) (V 4)),
   ([P (V 2) (S (V 3)) (V 4), P (V 2) (V 3) (V 5), E (.prec (V 0) (V 1)) (V 5) (V 6),
     P (V 3) (V 6) (V 7), P (V 2) (V 7) (V 8), E (V 1) (V 8) (V 9)], E (.prec (V 0) (V 1)) (V 4) (V 9)),
   ([P (V 1) (V 2) (V 3), E (V 0) (V 3) .zero], E (R (V 0)) (V 3) (V 2)),
   ([P (V 1) (V 2) (V 3), E (V 0) (V 3) (S (V 4)), P (V 1) (S (V 2)) (V 5), E (R (V 0)) (V 5) (V 6)],
      E (R (V 0)) (V 3) (V 6)),
   ([E (V 0) .zero (V 1)], T (V 0))]

def model : F → Prop
  | .prec .zero (.pair x (.pair y z)) => num x + num y = num z
  | .prec .succ (.pair x (.pair y z)) => num x * num y = num z
  | .prec .left (.pair x (.pair y z)) => Nat.pair (num x) (num y) = num z
  | .prec .right (.pair x (.pair y z)) => num z ∈ (prog x).eval (num y)
  | .prec (.pair .zero .zero) (.pair f (.pair _ _)) => ((prog f).eval 0).Dom
  | _ => False

lemma search_unfold (f : F) (a m y : ℕ) :
    y ∈ (rfind' f).eval (Nat.pair a m) ↔
      ∃ d, y = d + m ∧ 0 ∈ f.eval (Nat.pair a (d + m)) ∧
        ∀ i < d, ∃ k, k ∈ f.eval (Nat.pair a (i + m)) ∧ k ≠ 0 := by
  simp only [eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff]
  let p : ℕ → Part Bool := fun n => Part.map (fun v => decide (v = 0)) (f.eval (Nat.pair a (n+m)))
  change (∃ d, d ∈ Nat.rfind p ∧ d + m = y) ↔ _
  have hh (d : ℕ) : d ∈ Nat.rfind p ↔ true ∈ p d ∧ ∀ i < d, false ∈ p i := Nat.mem_rfind
  simp only [hh, p, Part.mem_map_iff, eq_comm (a := y)]
  aesop

lemma search_zero (f : F) (a m : ℕ) (h : 0 ∈ f.eval (Nat.pair a m)) :
    m ∈ (rfind' f).eval (Nat.pair a m) :=
  (search_unfold ..).2 ⟨0, by simp, by simpa using h, by simp⟩

lemma search_step (f : F) (a m k y : ℕ) (h : k+1 ∈ f.eval (Nat.pair a m))
    (hy : y ∈ (rfind' f).eval (Nat.pair a (m+1))) :
    y ∈ (rfind' f).eval (Nat.pair a m) := by
  obtain ⟨d, hd, hz, hp⟩ := (search_unfold ..).1 hy
  refine (search_unfold ..).2 ⟨d+1, by omega, ?_, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm 1 m] using hz
  · intro i hi
    cases i with
    | zero => exact ⟨k+1, by simpa using h, by omega⟩
    | succ i => simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 m] using hp i (by omega)

lemma eval_pair_mem (f g : F) (n z : ℕ) : z ∈ (pair f g).eval n ↔
    ∃ x y, x ∈ f.eval n ∧ y ∈ g.eval n ∧ Nat.pair x y = z := by
  simp [eval, Seq.seq]

lemma comp_mem (f g : F) (n y : ℕ) : y ∈ (comp f g).eval n ↔ ∃ x, x ∈ g.eval n ∧ y ∈ f.eval x :=
  Part.mem_bind_iff

lemma pr_mem (f g : F) (a m y : ℕ) : y ∈ (prec f g).eval (Nat.pair a (m+1)) ↔
    ∃ x, x ∈ (prec f g).eval (Nat.pair a m) ∧ y ∈ g.eval (Nat.pair a (Nat.pair m x)) := by
  rw [eval_prec_succ]
  exact Part.mem_bind_iff

lemma baseSound {r : Rule} (hr : r ∈ base) (σ : F → F)
    (hs : ∀ p ∈ r.1, model (inst σ p)) : model (inst σ r.2) := by
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;> subst r <;>
    simp [model, inst, num, prog] at hs ⊢
  · omega
  · rw [Nat.add_mul, Nat.one_mul, hs.1, Nat.add_comm, hs.2]
  · have hlt : num (σ (N 0)) < num (σ (N 1)) := by omega
    rw [Nat.pair, if_pos hlt, hs.2.1, hs.2.2]
  · have hlt : ¬ num (σ (N 0)) < num (σ (N 1)) := by omega
    rw [Nat.pair, if_neg hlt, hs.2.1, hs.2.2.1, hs.2.2.2]
  · exact Part.mem_some_iff.2 rfl
  · exact Part.mem_some_iff.2 rfl
  · simp [← hs, eval]
  · simp [← hs, eval]
  · exact (eval_pair_mem ..).2 ⟨_, _, hs.1, hs.2.1, hs.2.2⟩
  · exact (comp_mem ..).2 ⟨_, hs.1, hs.2⟩
  · simpa [← hs.1] using hs.2
  · rcases hs with ⟨h0, h1, hi, h2, h3, hz⟩
    rw [← h0, pr_mem]
    exact ⟨_, by simpa only [h1] using hi, by simpa only [h2, h3] using hz⟩
  · rw [← hs.1]
    exact search_zero _ _ _ (by simpa only [hs.1] using hs.2)
  · rcases hs with ⟨h0, hx, h1, hy⟩
    rw [← h0]
    exact search_step _ _ _ _ _ (by simpa only [h0] using hx) (by simpa only [h1] using hy)
  · exact hs.1

def argsSub (args : List F) (v : F) : F := args.getD (num v) .zero

lemma fire (i : Fin 17) (args : List F)
    (hs : List.Forall (fun p => Proves base (inst (argsSub args) p)) (base[i.val]'(i.isLt)).1) :
    Proves base (inst (argsSub args) (base[i.val]'(i.isLt)).2) :=
  Proves.infer (List.getElem_mem i.isLt) _ (List.forall_iff_forall_mem.mp hs)

lemma addFull (x y : ℕ) : Proves base (A (N x) (N y) (N (x+y))) := by
  induction x with
  | zero => rw [Nat.zero_add]; exact fire 0 [N y] trivial
  | succ x ih => rw [Nat.succ_add]; exact fire 1 [N x, N y, N (x+y)] ih

lemma mulFull (x y : ℕ) : Proves base (M (N x) (N y) (N (x*y))) := by
  induction x with
  | zero => rw [Nat.zero_mul]; exact fire 2 [N y] trivial
  | succ x ih =>
      rw [Nat.succ_mul, Nat.add_comm (x*y) y]
      exact fire 3 [N x, N y, N (x*y), N (y + x*y)] ⟨ih, addFull y (x*y)⟩

lemma pairFull (x y : ℕ) : Proves base (P (N x) (N y) (N (Nat.pair x y))) := by
  by_cases h : x < y
  · have hy : x+1+(y-(x+1)) = y := by omega
    have hA : Proves base (A (N (x+1)) (N (y-(x+1))) (N y)) := by
      simpa only [hy] using addFull (x+1) (y-(x+1))
    rw [Nat.pair, if_pos h]
    exact fire 4 [N x, N y, N (y-(x+1)), N (y*y), N (y*y+x)]
      ⟨hA, mulFull y y, addFull (y*y) x⟩
  · have hx : y+(x-y) = x := by omega
    have hA : Proves base (A (N y) (N (x-y)) (N x)) := by
      simpa only [hx] using addFull y (x-y)
    rw [Nat.pair, if_neg h]
    exact fire 5 [N x, N y, N (x-y), N (x*x), N (x*x+x), N (x*x+x+y)]
      ⟨hA, mulFull x x, addFull (x*x) x, addFull (x*x+x) y⟩

lemma evalFull (f : F) : ∀ n y : ℕ, y ∈ f.eval n → Proves base (E (qt f) (N n) (N y)) := by
  induction f with
  | zero =>
    intro n y h
    have e : y = 0 := Part.mem_some_iff.1 h
    subst y
    exact fire 6 [N n] trivial
  | succ =>
    intro n y h
    have e : y = n+1 := Part.mem_some_iff.1 h
    subst y
    exact fire 7 [N n] trivial
  | left =>
    intro n y h
    have e : y = n.unpair.1 := Part.mem_some_iff.1 h
    subst y
    have hh : Proves base (E .left (N (Nat.pair n.unpair.1 n.unpair.2)) (N n.unpair.1)) :=
      fire 8 [N n.unpair.1, N n.unpair.2, N (Nat.pair n.unpair.1 n.unpair.2)] (pairFull n.unpair.1 n.unpair.2)
    simpa only [Nat.pair_unpair, qt] using hh
  | right =>
    intro n y h
    have e : y = n.unpair.2 := Part.mem_some_iff.1 h
    subst y
    have hh : Proves base (E .right (N (Nat.pair n.unpair.1 n.unpair.2)) (N n.unpair.2)) :=
      fire 9 [N n.unpair.1, N n.unpair.2, N (Nat.pair n.unpair.1 n.unpair.2)] (pairFull n.unpair.1 n.unpair.2)
    simpa only [Nat.pair_unpair, qt] using hh
  | pair f g hf hg =>
    intro n y h
    obtain ⟨x, z, hx, hz, rfl⟩ := (eval_pair_mem ..).1 h
    exact fire 10 [qt f, qt g, N n, N x, N z, N (Nat.pair x z)]
      ⟨hf n x hx, hg n z hz, pairFull x z⟩
  | comp f g hf hg =>
    intro n y h
    obtain ⟨x, hx, hy⟩ := (comp_mem ..).1 h
    exact fire 11 [qt f, qt g, N n, N x, N y] ⟨hg n x hx, hf x y hy⟩
  | prec f g hf hg =>
    suffices h : ∀ a m y, y ∈ (prec f g).eval (Nat.pair a m) →
        Proves base (E (qt (prec f g)) (N (Nat.pair a m)) (N y)) by
      intro n y hn
      have hh := h n.unpair.1 n.unpair.2 y
      rw [Nat.pair_unpair] at hh
      exact hh hn
    intro a m
    induction m with
    | zero =>
      intro y hy
      rw [eval_prec_zero] at hy
      exact fire 12 [qt f, qt g, N a, N (Nat.pair a 0), N y] ⟨pairFull a 0, hf a y hy⟩
    | succ m ih =>
      intro y hy
      obtain ⟨i, hi, hy⟩ := (pr_mem ..).1 hy
      exact fire 13 [qt f, qt g, N a, N m, N (Nat.pair a (m+1)), N (Nat.pair a m), N i,
        N (Nat.pair m i), N (Nat.pair a (Nat.pair m i)), N y]
        ⟨pairFull a (m+1), pairFull a m, ih i hi, pairFull m i, pairFull a (Nat.pair m i), hg _ _ hy⟩
  | rfind' f hf =>
    suffices h : ∀ a m y, y ∈ (rfind' f).eval (Nat.pair a m) →
        Proves base (E (qt (rfind' f)) (N (Nat.pair a m)) (N y)) by
      intro n y hn
      have hh := h n.unpair.1 n.unpair.2 y
      rw [Nat.pair_unpair] at hh
      exact hh hn
    intro a
    suffices aux : ∀ d m, 0 ∈ f.eval (Nat.pair a (d + m)) →
        (∀ i < d, ∃ k, k ∈ f.eval (Nat.pair a (i + m)) ∧ k ≠ 0) →
        Proves base (E (qt (rfind' f)) (N (Nat.pair a m)) (N (d+m))) by
      intro m y hy
      obtain ⟨d, rfl, hz, hp⟩ := (search_unfold ..).1 hy
      exact aux d m hz hp
    intro d
    induction d with
    | zero =>
      intro m hz _
      simp only [Nat.zero_add] at hz ⊢
      exact fire 14 [qt f, N a, N m, N (Nat.pair a m)] ⟨pairFull a m, hf _ _ hz⟩
    | succ d ih =>
      intro m hz hp
      have hadd (i : ℕ) : i+1+m = i+(m+1) := by omega
      obtain ⟨k, hk, hn⟩ := hp 0 (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.zero_add] at hk
      rw [hadd] at hz ⊢
      have hnxt := ih (m+1) hz fun i hi => by
        simpa only [hadd] using hp (i+1) (by omega)
      exact fire 15 [qt f, N a, N m, N (Nat.pair a m), N k, N (Nat.pair a (m+1)), N (d+(m+1))]
        ⟨pairFull a m, hf _ _ hk, pairFull a (m+1), hnxt⟩

lemma haltFull (f : F) (h : (f.eval 0).Dom) : Proves base (T (qt f)) := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp h
  exact fire 16 [qt f, N y] (evalFull f 0 y hy)

lemma prime_qt : Primrec qt := by
  refine (Nat.Partrec.Code.primrec_recOn (α := F) (σ := F) Primrec.id
    (z := fun _ => .zero) (s := fun _ => .succ) (l := fun _ => .left) (r := fun _ => .right)
    (pr := fun _ _ _ a b => .pair a b) (co := fun _ _ _ a b => C a b)
    (pc := fun _ _ _ a b => .prec a b) (rf := fun _ _ a => R a)
    (Primrec.const _) (Primrec.const _) (Primrec.const _) (Primrec.const _) ?_ ?_ ?_ ?_).of_eq ?_
  · exact primrec₂_pair.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact primrec₂_comp.comp
      (primrec₂_pair.comp (Primrec.const right) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact primrec₂_prec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact primrec₂_comp.comp (Primrec.const right) (Primrec.snd.comp Primrec.snd)
  · intro f
    dsimp only [id]
    induction f <;> simp_all [qt]

lemma prime_query : Primrec (fun f : F => T (qt f)) :=
  primrec₂_prec.comp (Primrec.const _) (primrec₂_pair.comp prime_qt (Primrec.const _))

def extSys (f : F) : System := ([T (qt f)], V 0) :: base

lemma prime_ext : Primrec extSys :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp prime_query (Primrec.const []))
    (Primrec.const _)) (Primrec.const base)

lemma pmono {h j : System} (hj : ∀ r ∈ h, r ∈ j) {p : F} (hp : Proves h p) : Proves j p := by
  induction hp with
  | infer hr σ _ ih => exact Proves.infer (hj _ hr) σ ih

lemma base_valid {p : F} (hp : Proves base p) : model p := by
  induction hp with
  | infer hr σ _ ih => exact baseSound hr σ ih

lemma inst_query (σ : F → F) (f : F) : inst σ (T (qt f)) = T (qt f) := by
  simp [inst]

lemma model_query (f : F) : model (T (qt f)) ↔ (f.eval 0).Dom := by
  simp [model]

lemma computable_pull {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : ComputablePred p) (hf : Computable f) : ComputablePred (fun x => p (f x)) := by
  obtain ⟨d, hd⟩ := hp
  exact ⟨fun x => d (f x), hd.comp hf⟩

lemma base_hard : ¬ ComputablePred (Proves base) := by
  intro h
  apply ComputablePred.halting_problem 0
  exact (computable_pull h prime_query.to_comp).of_eq fun f =>
    ⟨fun h => (model_query f).1 (base_valid h), haltFull f⟩

lemma ext_dec (f : F) : ComputablePred (Proves (extSys f)) ↔ (f.eval 0).Dom := by
  constructor
  · intro hc
    by_contra hn
    apply base_hard
    apply hc.of_eq
    intro p
    constructor
    · intro hp
      induction hp with
      | infer hr σ _ ih =>
        rcases List.mem_cons.mp hr with rfl | hr
        · exfalso
          apply hn
          apply (model_query f).1
          have hh := ih (T (qt f)) (by simp)
          rw [inst_query] at hh
          exact base_valid hh
        · exact Proves.infer hr σ ih
    · exact pmono fun r hr => List.mem_cons_of_mem _ hr
  · intro hh
    have allp (p : F) : Proves (extSys f) p := by
      have proofT : Proves (extSys f) (T (qt f)) :=
        pmono (fun r hr => List.mem_cons_of_mem _ hr) (haltFull f hh)
      refine Proves.infer (r := ([T (qt f)], V 0)) (by simp [extSys]) (fun _ => p) ?_
      intro q hq
      simp only [List.mem_singleton] at hq
      simpa [hq, inst_query] using proofT
    exact (show ComputablePred (fun _ : F => True) from ⟨fun _ => isTrue trivial, Computable.const true⟩).of_eq
      fun p => ⟨fun _ => allp p, fun _ => trivial⟩

end OMA.S_mo_225204

open OMA.S_mo_225204

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225204.main) := by
  intro h
  exact ComputablePred.halting_problem 0 ((computable_pull h prime_ext.to_comp).of_eq ext_dec)