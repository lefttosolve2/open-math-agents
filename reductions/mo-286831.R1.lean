import OMAStatements.S_mo_286831

/-!
A reduction of MathOverflow 286831, asked by user6976.
Source: https://mathoverflow.net/questions/286831
Credit: @para1lel
The expansion-frontier approach was also noted on the desk by @romechenko
and @isaiahadams7. The remaining decidability problem is Problem 7.2 of
Golan-Polak and Sapir, https://arxiv.org/abs/2105.00531.
-/

namespace OMA.R_mo_286831_R1

open OMA.S_mo_286831 Relation

/-- In one parallel round, each letter can remain in place or expand to its two children. -/
private inductive Parallel {α : Type} (children : α → α → α → Prop) : List α → List α → Prop
  | nil : Parallel children [] []
  | keep {a xs ys} : Parallel children xs ys → Parallel children (a :: xs) (a :: ys)
  | split {a b c xs ys} : children c a b → Parallel children xs ys →
      Parallel children (c :: xs) (a :: b :: ys)

private theorem parallel_refl {α : Type} {r : α → α → α → Prop} (w : List α) : Parallel r w w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .keep ih

private theorem parallel_app {α : Type} {r : α → α → α → Prop} {x y u v : List α}
    (h : Parallel r x y) (k : Parallel r u v) : Parallel r (x ++ u) (y ++ v) := by
  induction h with
  | nil => exact k
  | keep _ ih => exact .keep ih
  | split hr _ ih => exact .split hr ih

private theorem parallel_diamond {α : Type} {r : α → α → α → Prop}
    (unique : ∀ c a b a' b', r c a b → r c a' b' → a = a' ∧ b = b')
    {x y z : List α} (hy : Parallel r x y) (hz : Parallel r x z) :
    ∃ w, Parallel r y w ∧ Parallel r z w := by
  induction hy generalizing z with
  | nil => cases hz; exact ⟨[], .nil, .nil⟩
  | keep _ ih =>
    cases hz with
    | keep h => obtain ⟨w, h₁, h₂⟩ := ih h; exact ⟨_, .keep h₁, .keep h₂⟩
    | split hr h => obtain ⟨w, h₁, h₂⟩ := ih h; exact ⟨_, .split hr h₁, .keep (.keep h₂)⟩
  | split hr _ ih =>
    cases hz with
    | keep h => obtain ⟨w, h₁, h₂⟩ := ih h; exact ⟨_, .keep (.keep h₁), .split hr h₂⟩
    | split hs h =>
      obtain ⟨rfl, rfl⟩ := unique _ _ _ _ _ hr hs
      obtain ⟨w, h₁, h₂⟩ := ih h
      exact ⟨_, .keep (.keep h₁), .keep (.keep h₂)⟩

private theorem reach_app {α : Type} {r : α → α → α → Prop} {x y u v : List α}
    (h : ReflTransGen (Parallel r) x y) (k : ReflTransGen (Parallel r) u v) :
    ReflTransGen (Parallel r) (x ++ u) (y ++ v) := by
  have h' : ReflTransGen (Parallel r) (x ++ u) (y ++ u) := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (parallel_app h (parallel_refl u))
  have k' : ReflTransGen (Parallel r) (y ++ u) (y ++ v) := by
    induction k with
    | refl => exact .refl
    | tail _ k ih => exact ih.tail (parallel_app (parallel_refl y) k)
  exact h'.trans k'

private theorem parallel_map {α β : Type} {r : α → α → α → Prop} {s : β → β → β → Prop}
    (f : α → β) (hf : ∀ c a b, r c a b → s (f c) (f a) (f b))
    {x y : List α} (h : Parallel r x y) : Parallel s (x.map f) (y.map f) := by
  induction h with
  | nil => exact .nil
  | keep _ ih => exact .keep ih
  | split hr _ ih => exact .split (hf _ _ _ hr) ih

private def word {n : ℕ} (u : FreeSemigroup (Fin n)) : List ℕ := u.head.val :: u.tail.map Fin.val

private theorem word_mul {n : ℕ} (u v : FreeSemigroup (Fin n)) : word (u * v) = word u ++ word v := by
  simp [word, List.map_append]

private def rawRule (rules : List Rule) (c a b : ℕ) : Prop := (a, b, c) ∈ rules

private theorem parallel_congr {n : ℕ} {rules : List Rule} {x y : List (Fin n)}
    (h : Parallel (fun c a b : Fin n => rawRule rules c.val a.val b.val) x y) :
    match x, y with
    | [], [] => True
    | a :: as, b :: bs => conGen (relation rules) ⟨a, as⟩ ⟨b, bs⟩
    | _, _ => False := by
  induction h with
  | nil => trivial
  | @keep a xs ys _ ih =>
    cases xs <;> cases ys
    · exact ConGen.Rel.refl _
    · exact ih.elim
    · exact ih.elim
    · exact ConGen.Rel.mul (ConGen.Rel.refl (FreeSemigroup.of a)) ih
  | @split a b c xs ys hr _ ih =>
    have hbase : conGen (relation rules) (FreeSemigroup.of c) (FreeSemigroup.of a * FreeSemigroup.of b) :=
      ConGen.Rel.symm (ConGen.Rel.of _ _ ⟨a, b, c, hr, rfl, rfl⟩)
    cases xs <;> cases ys
    · exact hbase
    · exact ih.elim
    · exact ih.elim
    · exact ConGen.Rel.mul hbase ih

private def encodedWord {n : ℕ} (u : FreeSemigroup (Fin n)) : List (Fin n) := u.head :: u.tail

private theorem reach_congr {n : ℕ} {rules : List Rule} {u : FreeSemigroup (Fin n)} {v : List (Fin n)}
    (h : ReflTransGen (Parallel (fun c a b : Fin n => rawRule rules c.val a.val b.val)) (encodedWord u) v) :
    ∃ w : FreeSemigroup (Fin n), encodedWord w = v ∧ conGen (relation rules) u w := by
  induction h with
  | refl => exact ⟨u, rfl, ConGen.Rel.refl _⟩
  | @tail x y _ hxy ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    have hs := parallel_congr hxy
    cases y with
    | nil => exact hs.elim
    | cons a rest => exact ⟨⟨a, rest⟩, rfl, ConGen.Rel.trans hw hs⟩

private theorem common_expansion {n : ℕ} {rules : List Rule} (valid : IsTreeLike n rules)
    (u v : FreeSemigroup (Fin n)) :
    conGen (relation rules) u v ↔
      Join (ReflTransGen (Parallel (rawRule rules))) (word u) (word v) := by
  constructor
  · intro h
    have hjoin : Equivalence (Join (ReflTransGen (Parallel (rawRule rules)))) := by
      apply equivalence_join_reflTransGen
      intro x y z hy hz
      obtain ⟨w, h₁, h₂⟩ := parallel_diamond (fun c a b a' b' h h' =>
        (valid.2.2 (a, b, c) h (a', b', c) h').mp rfl) hy hz
      exact ⟨w, ReflGen.single h₁, ReflTransGen.single h₂⟩
    change ConGen.Rel _ _ _ at h
    induction h with
    | of u v h =>
      obtain ⟨a, b, c, hr, rfl, rfl⟩ := h
      exact ⟨[a.val, b.val], .refl, .single (.split hr .nil)⟩
    | refl u => exact hjoin.refl _
    | symm _ ih => exact hjoin.symm ih
    | trans _ _ h₁ h₂ => exact hjoin.trans h₁ h₂
    | mul _ _ h₁ h₂ =>
      obtain ⟨x, hx₁, hx₂⟩ := h₁
      obtain ⟨y, hy₁, hy₂⟩ := h₂
      rw [word_mul, word_mul]
      exact ⟨x ++ y, reach_app hx₁ hy₁, reach_app hx₂ hy₂⟩
  · rintro ⟨w, hu, hv⟩
    let f (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ valid.1⟩
    have hf : ∀ c a b, rawRule rules c a b → rawRule rules (f c).val (f a).val (f b).val := by
      intro c a b h
      obtain ⟨ha, hb, hc⟩ := valid.2.1 _ h
      simpa [f, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h
    have hword (t : FreeSemigroup (Fin n)) : (word t).map f = encodedWord t := by
      have hval (a : Fin n) : f a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      simp [word, encodedWord, List.map_map, Function.comp_def, hval]
    have mapReach {x y : List ℕ} (h : ReflTransGen (Parallel (rawRule rules)) x y) :
        ReflTransGen (Parallel (fun c a b : Fin n => rawRule rules c.val a.val b.val))
          (x.map f) (y.map f) := by
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (parallel_map f hf h)
    obtain ⟨u', h₁, h₂⟩ := reach_congr (by simpa only [hword] using mapReach hu)
    obtain ⟨v', h₃, h₄⟩ := reach_congr (by simpa only [hword] using mapReach hv)
    have he : u' = v' := by
      have hw := h₁.trans h₃.symm
      simpa [encodedWord, FreeSemigroup.ext_iff] using hw
    exact ConGen.Rel.trans h₂ (he.symm ▸ ConGen.Rel.symm h₄)

private abbrev Word := List ℕ
private abbrev Pool := List Word

private def children (rules : List Rule) (c : ℕ) : Pool :=
  [c] :: rules.filterMap fun r => if r.2.2 = c then some [r.1, r.2.1] else none

private theorem mem_children (rules : List Rule) (c : ℕ) (w : Word) :
    w ∈ children rules c ↔ w = [c] ∨ ∃ a b, (a, b, c) ∈ rules ∧ w = [a, b] := by
  simp only [children, List.mem_cons, List.mem_filterMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨a, b, d⟩, hr, hw⟩
    by_cases h : d = c
    · subst d
      exact ⟨a, b, hr, by simpa using hw.symm⟩
    · simp [h] at hw
  · rintro ⟨a, b, hr, rfl⟩
    exact ⟨(a, b, c), hr, by simp⟩

private def prefixed (prefixes tails : Pool) : Pool :=
  prefixes.flatMap fun p => tails.map (p ++ ·)

private def next (rules : List Rule) (w : Word) : Pool :=
  w.foldr (fun c tails => prefixed (children rules c) tails) [[]]

private theorem mem_next (rules : List Rule) (u v : Word) :
    v ∈ next rules u ↔ Parallel (rawRule rules) u v := by
  induction u generalizing v with
  | nil =>
    constructor
    · intro h
      have : v = [] := by simpa [next] using h
      subst v
      exact .nil
    · intro h
      cases h
      simp [next]
  | cons c u ih =>
    change v ∈ prefixed (children rules c) (next rules u) ↔ _
    simp only [prefixed, List.mem_flatMap, List.mem_map, mem_children]
    constructor
    · rintro ⟨p, hp, t, ht, rfl⟩
      rcases hp with rfl | ⟨a, b, hr, rfl⟩
      · exact .keep ((ih t).mp ht)
      · exact .split hr ((ih t).mp ht)
    · intro h
      cases h with
      | keep h => exact ⟨[c], Or.inl rfl, _, (ih _).mpr h, rfl⟩
      | split hr h => exact ⟨_, Or.inr ⟨_, _, hr, rfl⟩, _, (ih _).mpr h, rfl⟩

/-- All frontiers obtained in the specified number of parallel rounds.
A frontier can stay in place for a round, so this also covers shorter derivations. -/
private def frontiers (rules : List Rule) (w : List ℕ) (rounds : ℕ) : List (List ℕ) :=
  rounds.rec [w] fun _ words => words.flatMap (next rules)

private theorem mem_frontiers_sound {rules : List Rule} {u v : Word} (k : ℕ)
    (h : v ∈ frontiers rules u k) : ReflTransGen (Parallel (rawRule rules)) u v := by
  induction k generalizing v with
  | zero =>
    have : v = u := by simpa [frontiers] using h
    subst v
    exact .refl
  | succ k ih =>
    change v ∈ (frontiers rules u k).flatMap (next rules) at h
    obtain ⟨m, hm, hv⟩ := List.mem_flatMap.mp h
    exact (ih hm).tail ((mem_next rules m v).mp hv)

private theorem mem_frontiers_complete {rules : List Rule} {u v : Word}
    (h : ReflTransGen (Parallel (rawRule rules)) u v) : ∃ k, v ∈ frontiers rules u k := by
  induction h with
  | refl => exact ⟨0, by simp [frontiers]⟩
  | tail _ h ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, List.mem_flatMap.mpr ⟨_, hk, (mem_next _ _ _).mpr h⟩⟩

private theorem frontiers_mono {rules : List Rule} {u v : Word} {j k : ℕ} (hjk : j ≤ k)
    (h : v ∈ frontiers rules u j) : v ∈ frontiers rules u k := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact List.mem_flatMap.mpr ⟨v, ih, (mem_next _ _ _).mpr (parallel_refl v)⟩

/-- Equality in the presentation is equivalent to meeting after a finite number of parallel rounds. -/
theorem equal_iff_frontiers_intersect {n : ℕ} {rules : List Rule} (valid : IsTreeLike n rules)
    (u v : FreeSemigroup (Fin n)) : conGen (relation rules) u v ↔
      ∃ k w, w ∈ frontiers rules (word u) k ∧ w ∈ frontiers rules (word v) k := by
  rw [common_expansion valid]
  constructor
  · rintro ⟨w, hu, hv⟩
    obtain ⟨i, hi⟩ := mem_frontiers_complete hu
    obtain ⟨j, hj⟩ := mem_frontiers_complete hv
    exact ⟨max i j, w, frontiers_mono (le_max_left _ _) hi, frontiers_mono (le_max_right _ _) hj⟩
  · rintro ⟨k, w, hu, hv⟩
    exact ⟨w, mem_frontiers_sound k hu, mem_frontiers_sound k hv⟩

open Primrec in
private theorem prim_children : Primrec₂ children := by
  let pick (p : List Rule × ℕ) (r : Rule) : Option Word :=
    if r.2.2 = p.2 then some [r.1, r.2.1] else none
  have hp : Primrec₂ pick := by
    change Primrec fun p : (List Rule × ℕ) × Rule => pick p.1 p.2
    unfold pick
    exact Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp snd)) (snd.comp fst))
      (option_some_iff.mpr (list_cons.comp (fst.comp snd)
        (list_cons.comp (fst.comp (snd.comp snd)) (const [])))) (const none)
  exact (list_cons.comp (list_cons.comp snd (const [])) (listFilterMap fst hp)).to₂

open Primrec in
private theorem prim_prefixed : Primrec₂ prefixed := by
  change Primrec (fun p : Pool × Pool => p.1.flatMap fun w => p.2.map (w ++ ·))
  apply list_flatMap fst
  change Primrec (fun p : (Pool × Pool) × Word => p.1.2.map (p.2 ++ ·))
  exact list_map (snd.comp fst) (list_append.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)

open Primrec in
private theorem prim_next : Primrec₂ next := by
  change Primrec (fun p : List Rule × Word =>
    p.2.foldr (fun c tails => prefixed (children p.1 c) tails) [[]])
  exact list_foldr snd (const [[]])
    (prim_prefixed.comp (prim_children.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂

open Primrec in
private theorem prim_frontiers : Primrec₂ (fun p : List Rule × Word => frontiers p.1 p.2) := by
  exact nat_rec (list_cons.comp snd (const []))
    (list_flatMap (snd.comp snd) (prim_next.comp₂ (fst.comp₂ (fst.comp₂ Primrec₂.left))
      Primrec₂.right)).to₂

private def singletons (n : ℕ) : Pool := (List.range n).map fun a => [a]

private def wordsThrough (n k : ℕ) : Pool :=
  k.rec [[]] fun _ smaller => [] :: prefixed (singletons n) smaller

private theorem mem_wordsThrough (n k : ℕ) (w : Word) :
    w ∈ wordsThrough n k ↔ w.length ≤ k ∧ ∀ a ∈ w, a < n := by
  induction k generalizing w with
  | zero => cases w <;> simp [wordsThrough]
  | succ k ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons a w =>
      change a :: w ∈ [] :: prefixed (singletons n) (wordsThrough n k) ↔ _
      simp only [List.mem_cons, List.cons_ne_nil, false_or, prefixed, List.mem_flatMap,
        singletons, List.mem_map, List.mem_range, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, u, hu, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨((ih _).mp hu).1, fun b hb => hb.elim (fun h => h.symm ▸ hc) (((ih _).mp hu).2 b)⟩
      · rintro ⟨hlen, hlt⟩
        exact ⟨[a], ⟨a, hlt a (by simp), rfl⟩, w,
          (ih w).mpr ⟨hlen, fun b hb => hlt b (by simp [hb])⟩, rfl⟩

open Primrec in
private theorem prim_wordsThrough : Primrec₂ wordsThrough := by
  have hs : Primrec singletons := list_map list_range (list_cons.comp snd (const [])).to₂
  exact nat_rec (const [[]])
    (list_cons.comp (const []) (prim_prefixed.comp (hs.comp fst) (snd.comp snd))).to₂

open Primrec in
private theorem prim_any {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {test : α → β → Bool} (hx : Primrec xs) (ht : Primrec₂ test) :
    Primrec fun a => (xs a).any (test a) := by
  have hp : Primrec (fun p : List Bool => p.foldr (· || ·) false) :=
    list_foldr Primrec.id (const false)
      (Primrec.or.comp₂ (fst.comp₂ Primrec₂.right) (snd.comp₂ Primrec₂.right))
  refine (hp.comp (list_map hx ht)).of_eq fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih => simp [ih]

private def intersects (left right : Pool) : Bool :=
  left.any fun w => right.any fun v => decide (v = w)

open Primrec in
private theorem prim_intersects : Primrec₂ intersects := by
  have heq : Primrec₂ (fun v w : Word => decide (v = w)) := Primrec.eq.decide
  have hmem : Primrec (fun p : (Pool × Pool) × Word => p.1.2.any fun v => decide (v = p.2)) :=
    prim_any (snd.comp fst) (heq.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact (prim_any fst hmem.to₂).to₂

private def candidate (p : List Rule × ℕ) (w : Word) : Bool :=
  decide (w ≠ []) && intersects (frontiers p.1 (w ++ w) p.2) (frontiers p.1 w p.2)

open Primrec in
private theorem prim_candidate : Primrec₂ candidate := by
  have hr : Primrec (fun p : (List Rule × ℕ) × Word => p.1.1) := fst.comp fst
  have hk : Primrec (fun p : (List Rule × ℕ) × Word => p.1.2) := snd.comp fst
  have hn : Primrec (fun p : (List Rule × ℕ) × Word => decide (p.2 ≠ [])) :=
    (Primrec.eq.comp snd (const ([] : Word))).not.decide
  exact (Primrec.and.comp hn (prim_intersects.comp
    (prim_frontiers.comp (hr.pair (list_append.comp snd snd)) hk)
    (prim_frontiers.comp (hr.pair snd) hk))).to₂

private def search (data : (ℕ × List Rule) × ℕ × ℕ) : Bool :=
  (wordsThrough data.1.1 data.2.1).any (candidate (data.1.2, data.2.2))

open Primrec in
private theorem prim_search : Primrec search := by
  apply prim_any (prim_wordsThrough.comp (fst.comp fst) (fst.comp snd))
  exact prim_candidate.comp₂
    ((snd.comp fst).pair (snd.comp snd) |>.comp₂ Primrec₂.left) Primrec₂.right

private theorem candidate_spec (rules : List Rule) (k : ℕ) (w : Word) :
    candidate (rules, k) w = true ↔
      w ≠ [] ∧ ∃ v, v ∈ frontiers rules (w ++ w) k ∧ v ∈ frontiers rules w k := by
  simp only [candidate, Bool.and_eq_true, decide_eq_true_eq, intersects, List.any_eq_true]
  constructor
  · rintro ⟨hne, v, hv, t, ht, he⟩
    exact ⟨hne, v, hv, he ▸ ht⟩
  · rintro ⟨hne, v, h₁, h₂⟩
    exact ⟨hne, v, h₁, v, h₂, rfl⟩

private theorem word_letters {n : ℕ} (u : FreeSemigroup (Fin n)) : ∀ a ∈ word u, a < n := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact u.head.isLt
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.isLt

private theorem word_length {n : ℕ} (u : FreeSemigroup (Fin n)) : (word u).length = u.length := by
  simp [word, FreeSemigroup.length]

private theorem exists_word {n : ℕ} (hn : 0 < n) {w : Word}
    (hne : w ≠ []) (hw : ∀ a ∈ w, a < n) : ∃ u : FreeSemigroup (Fin n), word u = w := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    let f (b : ℕ) : Fin n := ⟨b % n, Nat.mod_lt _ hn⟩
    refine ⟨⟨f a, w.map f⟩, ?_⟩
    suffices h : (a :: w).map (fun b => (f b).val) = a :: w by
      simpa [word, List.map_map, Function.comp_def] using h
    conv_rhs => rw [← List.map_id (a :: w)]
    exact List.map_congr_left fun b hb => Nat.mod_eq_of_lt (hw b hb)

/-- A computable word-length bound for the shortest idempotent witness. -/
def H1 : Prop := ∃ bound : ℕ × List (ℕ × ℕ × ℕ) → ℕ, Computable bound ∧
  ∀ n rules, IsTreeLike n rules → HasIdempotent n rules →
    ∃ u : FreeSemigroup (Fin n), u.length ≤ bound (n, rules) ∧ conGen (relation rules) (u * u) u

/-- A computable bound on parallel expansion rounds for idempotent witnesses
of a prescribed length. -/
def H2 : Prop := ∃ bound : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ → ℕ, Computable bound ∧
  let expand (rules : List (ℕ × ℕ × ℕ)) (w : List ℕ) : List (List ℕ) :=
    w.foldr (fun c tails =>
      let choices := [c] :: rules.filterMap fun r => if r.2.2 = c then some [r.1, r.2.1] else none
      choices.flatMap fun p => tails.map (p ++ ·)) [[]]
  let reachable (rules : List (ℕ × ℕ × ℕ)) (w : List ℕ) (rounds : ℕ) : List (List ℕ) :=
    rounds.rec [w] fun _ words => words.flatMap (expand rules)
  ∀ n rules len, IsTreeLike n rules → ∀ u : FreeSemigroup (Fin n),
    u.length ≤ len → conGen (relation rules) (u * u) u →
    let w := u.head.val :: u.tail.map Fin.val
    let k := bound ((n, rules), len)
    ∃ v, v ∈ reachable rules (w ++ w) k ∧ v ∈ reachable rules w k

theorem main : H1 → H2 → type_of% @OMA.S_mo_286831.main := by
  rintro ⟨lengthBound, hl, hlSpec⟩ ⟨roundBound, hr, hrSpec⟩
  let decideIdempotent (p : ℕ × List Rule) := search (p, lengthBound p, roundBound (p, lengthBound p))
  have hcomp : Computable decideIdempotent :=
    prim_search.to_comp.comp (Computable.id.pair (hl.pair (hr.comp (Computable.id.pair hl))))
  refine ⟨decideIdempotent, hcomp, fun n rules valid => ?_⟩
  simp only [decideIdempotent, search, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, ht⟩
    obtain ⟨hne, v, h₁, h₂⟩ := (candidate_spec _ _ _).mp ht
    obtain ⟨u, rfl⟩ := exists_word valid.1 hne ((mem_wordsThrough _ _ _).mp hw).2
    refine ⟨u, (equal_iff_frontiers_intersect valid (u * u) u).mpr ⟨_, v, ?_, h₂⟩⟩
    simpa only [word_mul] using h₁
  · intro h
    obtain ⟨u, hlen, hu⟩ := hlSpec n rules valid h
    refine ⟨word u, (mem_wordsThrough _ _ _).mpr ⟨?_, word_letters u⟩,
      (candidate_spec _ _ _).mpr ⟨by simp [word], hrSpec n rules _ valid u hlen hu⟩⟩
    simpa only [word_length] using hlen

end OMA.R_mo_286831_R1
