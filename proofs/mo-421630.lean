import OMAStatements.S_mo_421630

/-!
# Sharp Frege line counts

Source: https://mathoverflow.net/questions/421630
Credit: @MacChan1203

Mark the truth constant and the conjunctions introduced on scheme lines.
Interpret an unmarked conjunction as false even when both arguments are
true. This semantics is sound for all lines of the proof. At equality
every scheme line has to introduce a mark. In that restricted calculus
an unequal pair also costs a separate intermediate implication.

For the opposite extreme, two scheme lines either do not interact, or
the larger is an implication from the smaller. Size comparisons then
bound the entire closure, including when lines can be reused.
-/

open OMA.S_mo_421630 OMA.S_mo_421630.F Finset

namespace OMA.FregeCounts

variable {e : Bool} {a m : ℕ} {S : Finset F} {p q : F}

/-- Backward slicing. A retained inference adds at most one outstanding goal. -/
lemma trim (d : Lines e a m S) (T : Finset F) (ht : T ⊆ S) :
    ∃ b k U, Lines e b k U ∧ T ⊆ U ∧ b ≤ a ∧ k ≤ m ∧ b ≤ k + T.card := by
  induction d generalizing T with
  | start => exact ⟨0, 0, ∅, .start, ht, by omega, by omega, by omega⟩
  | @add a m S x d h ih =>
    by_cases hx : x ∈ T
    · have sub : T.erase x ⊆ S := by
        intro y hy
        obtain ⟨h1,h2⟩ := mem_erase.mp hy
        exact (mem_insert.mp (ht h2)).resolve_left h1
      obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := ih _ sub
      have eq := card_erase_add_one hx
      refine ⟨b+1,k,_,r.add h,?_,by omega,hk,by omega⟩
      intro y hy
      by_cases he : y = x
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (hu (mem_erase.mpr ⟨he,hy⟩)))
    · have sub : T ⊆ S := fun y hy =>
        (mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction)
      obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := ih _ sub
      exact ⟨b,k,U,r,hu,by omega,hk,hc⟩
  | @mp a m S x y d hx hi ih =>
    by_cases hy : y ∈ T
    · let V := insert x (insert (imp x y) (T.erase y))
      have sub : V ⊆ S := by
        intro z hz
        simp only [V, mem_insert, mem_erase] at hz
        rcases hz with rfl | rfl | ⟨hne,hz⟩
        · exact hx
        · exact hi
        · exact (mem_insert.mp (ht hz)).resolve_left hne
      obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := ih V sub
      have eq := card_erase_add_one hy
      have le : V.card ≤ (T.erase y).card + 2 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
      refine ⟨b,k+1,_,r.mp (p := x) (q := y) (hu (by simp [V])) (hu (by simp [V])),
        ?_,hb,by omega,by omega⟩
      intro z hz
      by_cases he : z = y
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (hu (by simp [V,he,hz])))
    · have sub : T ⊆ S := fun z hz =>
        (mem_insert.mp (ht hz)).resolve_left (by rintro rfl; contradiction)
      obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := ih _ sub
      exact ⟨b,k,U,r,hu,hb,by omega,hc⟩

lemma edges (h : Shortest e p a m) : a ≤ m + 1 := by
  obtain ⟨⟨S,d,hp⟩,lo⟩ := h
  obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := trim d {p} (singleton_subset_iff.mpr hp)
  have := lo b k ⟨U,r,hu (mem_singleton_self _)⟩
  rw [card_singleton] at hc
  omega

/-- A finite record of the available scheme lines and rule outputs. -/
inductive Reach (B P : Finset F) : F → Prop where
  | base {x} (hx : x ∈ B) : Reach B P x
  | rule {x y} (hx : Reach B P x) (hi : Reach B P (imp x y)) (hy : y ∈ P) : Reach B P y

variable {B P : Finset F}

lemma enlarge {B' P' : Finset F} (hb : B ⊆ B') (hp : P ⊆ P')
    (d : Reach B P p) : Reach B' P' p := by
  induction d with
  | base hx => exact .base (hb hx)
  | rule _ _ hy i j => exact .rule i j (hp hy)

lemma record (d : Lines e a m S) :
    ∃ B P : Finset F, B.card ≤ a ∧ P.card ≤ m ∧
      (∀ x ∈ B, Scheme e x) ∧ ∀ x ∈ S, Reach B P x := by
  induction d with
  | start => exact ⟨∅,∅,by simp,by simp,by simp,by simp⟩
  | @add a m S x _ hs ih =>
    obtain ⟨B,P,hb,hp,ax,r⟩ := ih
    refine ⟨insert x B,P,(card_insert_le _ _).trans (by omega),hp,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact hs
      · exact ax y h
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact .base (mem_insert_self ..)
      · exact enlarge (subset_insert ..) (Subset.refl _) (r y h)
  | @mp a m S x y _ hx hi ih =>
    obtain ⟨B,P,hb,hp,ax,r⟩ := ih
    refine ⟨B,insert y P,hb,(card_insert_le _ _).trans (by omega),ax,?_⟩
    have lift : ∀ t ∈ S, Reach B (insert y P) t :=
      fun t h => enlarge (Subset.refl _) (subset_insert ..) (r t h)
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact .rule (lift _ hx) (lift _ hi) (mem_insert_self ..)
    · exact lift _ h

inductive Intro : F → Prop where
  | truth : Intro unit
  | diag (x : F) : Intro (imp x (pair x x))
  | join (x y : F) : Intro (imp x (imp y (pair x y)))

def tag : F → F
  | imp _ (imp _ (pair x y)) => pair x y
  | imp _ (pair x y) => pair x y
  | _ => unit

def val (M : Finset F) : F → Prop
  | atom _ => False
  | unit => unit ∈ M
  | neg x => ¬ val M x
  | imp x y => val M x → val M y
  | pair x y => pair x y ∈ M ∧ val M x ∧ val M y

lemma markValid (ax : ∀ x ∈ B, Scheme e x) (d : Reach B P p)
    (M : Finset F) (hm : ∀ x ∈ B, Intro x → tag x ∈ M) : val M p := by
  induction d with
  | @base x h =>
    have mark := hm x h
    cases ax x h with
    | truth _ => exact mark .truth
    | k x y => simp only [val]; exact fun h _ => h
    | s x y z => simp only [val]; exact fun f g a => f a (g a)
    | c x y => simp only [val]; exact fun f g => by by_contra h; exact f h (g h)
    | left _ x y => simp only [val]; exact fun h => h.2.1
    | right _ x y => simp only [val]; exact fun h => h.2.2
    | diag _ x => simp only [val]; exact fun h => ⟨mark (.diag x),h,h⟩
    | join _ x y => simp only [val]; exact fun h k => ⟨mark (.join x y),h,k⟩
  | rule _ _ _ i j => exact j i

def marks : F → Finset F
  | pair x y => insert (pair x y) (marks y)
  | unit => {unit}
  | _ => ∅

lemma marked {M : Finset F} (h : val M p) : marks p ⊆ M := by
  induction p with
  | pair x y _ ih =>
    simp only [val] at h
    exact insert_subset h.1 (ih h.2.2)
  | unit => exact singleton_subset_iff.mpr h
  | _ => simp [marks]

lemma countMarks (ax : ∀ x ∈ B, Scheme e x) (d : Reach B P p) :
    (marks p).card ≤ B.card ∧ ((marks p).card = B.card → ∀ x ∈ B, Intro x) := by
  classical
  let C := B.filter Intro
  have hi : marks p ⊆ C.image tag := marked (markValid ax d _ (by
    intro x hx h; exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)))
  have hc : C ⊆ B := filter_subset _ _
  have hle := (card_le_card hi).trans card_image_le
  refine ⟨hle.trans (card_le_card hc),?_⟩
  intro he x hx
  have heq : C = B := eq_of_subset_of_card_le hc (by omega)
  exact (mem_filter.mp (show x ∈ C from heq.symm ▸ hx)).2

/-- In an introduction-only derivation the only arrows beyond the
schemes are those produced by the first application of pairing. -/
inductive Shape (P : Finset F) : F → Prop where
  | init {x : F} : Intro x → Shape P x
  | mid {x y : F} : imp y (pair x y) ∈ P → Shape P (imp y (pair x y))
  | built {x y : F} : pair x y ∈ P → (x ≠ y → imp y (pair x y) ∈ P) →
      Shape P y → Shape P (pair x y)

lemma shape (ax : ∀ x ∈ B, Intro x) (d : Reach B P p) : Shape P p := by
  induction d with
  | base h => exact .init (ax _ h)
  | rule _ _ hy i j =>
    cases j with
    | init h =>
      cases h with
      | diag x => exact .built hy (by simp) i
      | join x y => exact .mid hy
    | mid h => exact .built hy (fun _ => h) i

def needs : F → Finset F
  | pair x y => insert (pair x y)
      (if x = y then needs y else insert (imp y (pair x y)) (needs y))
  | _ => ∅

lemma needed (h : Shape P p) : needs p ⊆ P := by
  induction h with
  | init h => cases h <;> simp [needs]
  | mid => simp [needs]
  | @built x y h hi _ ih =>
    rw [needs]
    refine insert_subset h ?_
    split
    · exact ih
    · exact insert_subset (hi (by assumption)) ih

def depth : F → ℕ
  | pair _ y => depth y + 1
  | imp _ y => depth y
  | _ => 0

lemma shallow (x : F) : ∀ z ∈ marks x ∪ needs x, depth z ≤ depth x := by
  induction x with
  | pair x y _ ih =>
    intro z hz
    have prev (h : z ∈ marks y ∨ z ∈ needs y) : depth z ≤ depth (pair x y) :=
      Nat.le_succ_of_le (ih z (mem_union.mpr h))
    simp only [mem_union,marks,needs,mem_insert] at hz
    rcases hz with (rfl | h) | rfl | h
    · exact le_rfl
    · exact prev (.inl h)
    · exact le_rfl
    · split at h
      · exact prev (.inr h)
      · rcases mem_insert.mp h with rfl | h
        · exact le_rfl
        · exact prev (.inr h)
  | _ => simp [marks, needs]

lemma counts (x : F) (n : ℕ) :
    (marks (tower x n)).card = n + (marks x).card ∧
    (needs (tower x n)).card = n + (needs x).card := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    let t := tower x n
    have h : pair t t ∉ marks t ∪ needs t := by
      intro hp
      have := shallow t _ hp
      simp only [depth] at this; omega
    have h1 : pair t t ∉ marks t := fun u => h (mem_union_left _ u)
    have h2 : pair t t ∉ needs t := fun u => h (mem_union_right _ u)
    change (marks (pair t t)).card = _ ∧ (needs (pair t t)).card = _
    rw [marks, needs, if_pos rfl, card_insert_of_notMem h1, card_insert_of_notMem h2]
    unfold t
    omega

lemma lower (h : ProofOf e p a m) :
    2 * (marks p).card ≤ a + m + 1 ∧
    ((marks p).card + (needs p).card ≤ a + m ∨ 2 * (marks p).card + 1 ≤ a + m) := by
  obtain ⟨S,d,hp⟩ := h
  obtain ⟨b,k,U,r,hu,hb,hk,hc⟩ := trim d {p} (singleton_subset_iff.mpr hp)
  rw [card_singleton] at hc
  obtain ⟨B,P,cb,cp,ax,rr⟩ := record r
  have reach := rr p (hu (mem_singleton_self _))
  obtain ⟨le,eq⟩ := countMarks ax reach
  refine ⟨by omega,?_⟩
  by_cases he : (marks p).card = B.card
  · have := card_le_card (needed (shape (eq he) reach))
    omega
  · omega

lemma climb (h : ProofOf true p a m) (n : ℕ) :
    ProofOf true (tower p n) (n + a) (n + m) := by
  induction n with
  | zero => simpa [tower] using h
  | succ n ih =>
    obtain ⟨S,d,hp⟩ := ih
    have hh := (d.add (.diag rfl (tower p n))).mp
      (mem_insert_of_mem hp) (mem_insert_self ..)
    rw [Nat.succ_add, Nat.succ_add]
    exact ⟨_,hh,mem_insert_self ..⟩

lemma startSeed : ProofOf true seed 4 5 := by
  let t := pair unit unit
  let u := pair unit t
  have d := (Lines.start (e := true)).add (.truth rfl)
  have g := (d.add (.diag rfl unit)).mp (p := unit) (q := t)
    (by simp) (mem_insert_self ..)
  have j := (g.add (.join rfl unit t)).mp (p := unit) (q := imp t u)
    (by simp) (mem_insert_self ..)
  have k := j.mp (p := t) (q := u) (by simp) (mem_insert_self ..)
  have l := (k.add (.join rfl unit u)).mp (p := unit) (q := imp u seed)
    (by simp) (mem_insert_self ..)
  exact ⟨_,l.mp (p := u) (q := seed) (by simp) (mem_insert_self ..),mem_insert_self ..⟩

lemma validTower (v : ℕ → Prop) (h : holds v p) (n : ℕ) : holds v (tower p n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact And.intro ih ih

def mass : F → ℕ
  | neg x => mass x + 1
  | imp x y | pair x y => mass x + mass y + 1
  | _ => 1

lemma firstStep (hx : Scheme e p) (hi : Scheme e (imp p q)) :
    mass p ≤ mass q ∧
    ∀ z, q = imp p z → z = p ∨ z = pair p p := by
  cases hi with
  | left => cases hx
  | right => cases hx
  | k x y =>
    constructor
    · simp only [mass]; omega
    · intro z h; exact .inl (F.imp.inj h).2.symm
  | s x y z =>
    constructor
    · simp only [mass]; omega
    · intro w h
      have hh := congrArg mass (F.imp.inj h).1
      simp only [mass] at hh
      omega
  | c x y =>
    constructor
    · simp only [mass]; omega
    · intro w h
      have hh := congrArg mass (F.imp.inj h).1
      simp only [mass] at hh
      omega
  | join _ x y =>
    constructor
    · simp only [mass]; omega
    · intro z h
      obtain ⟨rfl,rfl⟩ := F.imp.inj h
      exact .inr rfl
  | diag _ x =>
    constructor
    · simp only [mass]; omega
    · intro z h; cases h

def pool (x y z : F) : Prop :=
  z = x ∨ z = imp x y ∨ z = y ∨ (y = imp x (pair x x) ∧ z = pair x x)

lemma closed {x y : F} (hx : Scheme e x) (hi : Scheme e (imp x y))
    (hu : pool x y p) (hv : pool x y (imp p q)) : pool x y q := by
  obtain ⟨hm,hf⟩ := firstStep hx hi
  rcases hv with h | h | h | ⟨_,h⟩
  · have lt : mass p < mass x := by rw [← h]; simp only [mass]; omega
    rcases hu with rfl | rfl | rfl | ⟨_,rfl⟩ <;> (try simp only [mass] at lt) <;> omega
  · exact .inr (.inr (.inl (F.imp.inj h).2))
  · have lt : mass p < mass y := by rw [← h]; simp only [mass]; omega
    have eq : p = x := by
      rcases hu with h1 | h1 | h1 | ⟨h1,h2⟩
      · exact h1
      · rw [h1] at lt; simp only [mass] at lt; omega
      · rw [h1] at lt; omega
      · exact (F.imp.inj (h.trans h1)).1
    subst p
    rcases hf _ h.symm with he | he
    · exact .inl he
    · exact .inr (.inr (.inr ⟨by rw [←h,he],he⟩))
  · cases h

lemma oneLine (h : Scheme e p) : ProofOf e p 1 0 :=
  ⟨_,Lines.start.add h,mem_insert_self ..⟩

lemma twoLines (h : Shortest e p 2 m) : m ≤ 2 := by
  obtain ⟨⟨S,d,hp⟩,lo⟩ := h
  obtain ⟨B,P,cb,_,ax,r⟩ := record d
  have hr := r p hp
  by_cases ht : ∃ x y, x ∈ B ∧ imp x y ∈ B
  · obtain ⟨x,y,hx,hi⟩ := ht
    have ax1 := ax _ hx
    have ax2 := ax _ hi
    have sub : ({x,imp x y} : Finset F) ⊆ B := by
      exact insert_subset hx (singleton_subset_iff.mpr hi)
    have ne : x ≠ imp x y := by
      intro h
      have := congrArg mass h
      simp only [mass] at this
      omega
    have beq := eq_of_subset_of_card_le sub (by simpa [ne] using cb)
    have small : ∀ z, Reach B P z → pool x y z := by
      intro z hz
      induction hz with
      | base h =>
        rw [← beq] at h
        simp only [mem_insert, mem_singleton] at h
        exact h.elim Or.inl (fun u => .inr (.inl u))
      | rule _ _ _ i j => exact closed ax1 ax2 i j
    have g := ((Lines.start.add ax1).add ax2).mp (p := x) (q := y)
      (by simp) (mem_insert_self ..)
    rcases small _ hr with he | he | he | ⟨hy,he⟩
    · subst p; have := lo _ _ (oneLine ax1); omega
    · subst p; have := lo _ _ (oneLine ax2); omega
    · subst p; have := lo 2 1 ⟨_,g,mem_insert_self ..⟩; omega
    · subst p
      subst y
      have z := g.mp (p := x) (q := pair x x) (by simp) (mem_insert_self ..)
      have := lo 2 2 ⟨_,z,mem_insert_self ..⟩
      omega
  · have orig : ∀ z, Reach B P z → z ∈ B := by
      intro z hz
      induction hz with
      | base h => exact h
      | rule _ _ _ i j => exact False.elim (ht ⟨_,_,i,j⟩)
    have := lo _ _ (oneLine (ax _ (orig _ hr)))
    omega

end OMA.FregeCounts

open OMA.FregeCounts

theorem OMA.solution : type_of% @OMA.S_mo_421630.main := by
  refine ⟨?_,?_,fun _ _ _ h => edges h,fun _ _ _ h => twoLines h⟩
  · intro n
    refine ⟨fun v => validTower v (by simp [seed,holds]) n, climb startSeed n,?_⟩
    intro a m h
    have hm : (marks seed).card = 4 := by decide
    have hn : (needs seed).card = 5 := by decide
    have c := counts seed n
    have l := lower h
    omega
  · intro n
    refine ⟨fun v => validTower v (by simp [holds]) n,?_,?_⟩
    · simpa using climb (oneLine (Scheme.truth rfl)) n
    · intro a m h
      have hm : (marks unit).card = 1 := by decide
      have c := counts unit n
      have l := lower h
      omega
