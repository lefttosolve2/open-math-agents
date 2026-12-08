import OMAStatements.S_mo_405567
namespace OMA.R405567
open OMA.S_mo_405567 FirstOrder FirstOrder.Language
variable {M : Type} (E : M → M → Prop)
abbrev Val (M : Type) (n : ℕ) := Fin n → M
def D {n} (P : Val M n → Prop) := letI := membershipStructure E; ∃ f : membershipLanguage.BoundedFormula M n, ∀ x, f.Realize id x ↔ P x
def T {n} (g : Val M n → M) := ∃ a : M ⊕ Fin n, ∀ x, Sum.elim id x a = g x
lemma tc {n} (c : M) : T (n := n) (fun _ => c) := ⟨.inl c, fun _ => rfl⟩
lemma tv {n} (i : Fin n) : T (M := M) (fun x => x i) := ⟨.inr i, fun _ => rfl⟩
variable {E} {n : ℕ} {p q : Val M n → Prop} {g h : Val M n → M}
lemma dmem (a : T g) (b : T h) : D E (fun s => E (g s) (h s)) := by
  obtain ⟨i,hi⟩ := a; obtain ⟨j,hj⟩ := b
  exact ⟨.rel (⟨rfl⟩ : membershipLanguage.Relations 2) ![.var i,.var j], fun x => by dsimp only; rw [← hi x, ← hj x]; rfl⟩
lemma deq (a : T g) (b : T h) : D E (fun s => g s = h s) := by
  obtain ⟨i,hi⟩ := a; obtain ⟨j,hj⟩ := b
  exact ⟨.equal (.var i) (.var j), fun x => by dsimp only; rw [← hi x, ← hj x]; rfl⟩
lemma dand (a : D E p) (b : D E q) : D E (fun s => p s ∧ q s) := by
  obtain ⟨f,hf⟩ := a; obtain ⟨g,hg⟩ := b; letI := membershipStructure E
  exact ⟨f ⊓ g, fun s => BoundedFormula.realize_inf.trans ((hf s).and (hg s))⟩
lemma dimp (a : D E p) (b : D E q) : D E (fun s => p s → q s) := by
  obtain ⟨f,hf⟩ := a; obtain ⟨g,hg⟩ := b
  exact ⟨f.imp g, fun s => (hf s).imp (hg s)⟩
lemma dnot (a : D E p) : D E (fun s => ¬p s) := by
  obtain ⟨f,hf⟩ := a; exact ⟨f.not, fun s => (hf s).not⟩
lemma dor (a : D E p) (b : D E q) : D E (fun s => p s ∨ q s) := by
  obtain ⟨f,hf⟩ := a; obtain ⟨g,hg⟩ := b; letI := membershipStructure E
  exact ⟨f ⊔ g, fun s => BoundedFormula.realize_sup.trans ((hf s).or (hg s))⟩
lemma diff (a : D E p) (b : D E q) : D E (fun s => p s ↔ q s) := by
  obtain ⟨f,hf⟩ := a; obtain ⟨g,hg⟩ := b; letI := membershipStructure E
  exact ⟨f.iff g, fun s => BoundedFormula.realize_iff.trans (iff_congr (hf s) (hg s))⟩
lemma dall {r : Val M n → M → Prop} (h : D E (fun s => r (Fin.init s) (s (Fin.last n)))) : D E (fun s => ∀ z, r s z) := by
  obtain ⟨f,hf⟩ := h; exact ⟨f.all, fun s => forall_congr' fun z => by simpa using hf (Fin.snoc s z)⟩
lemma dex {r : Val M n → M → Prop} (h : D E (fun s => r (Fin.init s) (s (Fin.last n)))) : D E (fun s => ∃ z, r s z) := by
  obtain ⟨f,hf⟩ := h; letI := membershipStructure E
  exact ⟨f.ex, fun s => BoundedFormula.realize_ex.trans (exists_congr fun z => by simpa using hf (Fin.snoc s z))⟩
lemma separate (Z : modelsZF E) (a : M) (P : M → Prop) (h : D E (fun s : Val M 1 => P (s 0)) := by
    repeat' first | apply dmem | apply deq | apply dnot | apply dimp | apply dall | apply dex | apply dand | apply dor | apply diff | apply tv | apply tc) : ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  classical
  letI := membershipStructure E
  obtain ⟨f,hf⟩ := h
  let e := Fintype.equivFin f.freeVarFinset
  obtain ⟨b,hb⟩ := Z.2.2.2.2.2.2.2.1 _ (f.restrictFreeVar e) (fun k => (e.symm k : M)) a
  refine ⟨b, fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
  exact (BoundedFormula.realize_restrictFreeVar id (by simp [e])).trans (hf ![x])

def sub (E : M → M → Prop) (x y : M) := ∀ z, E z x → E z y
def ord (E : M → M → Prop) (x : M) := isTransitiveSet E x ∧ ∀ y, E y x → isTransitiveSet E y
def cmp (E : M → M → Prop) (x y : M) := E x y ∨ x = y ∨ E y x
lemma minLemma (Z : modelsZF E) (s : M) (P : M → Prop) (hs : ∃ b, ∀ x, E x b ↔ E x s ∧ P x) (he : ∃ x, E x s ∧ P x) : ∃ x, E x s ∧ P x ∧ ∀ z, E z x → E z s → ¬P z := by
  obtain ⟨b,hb⟩ := hs; obtain ⟨z,hz⟩ := he
  obtain ⟨m,hm,hm'⟩ := Z.2.2.2.2.2.2.1 b ⟨z,(hb _).2 hz⟩
  exact ⟨m, ((hb _).1 hm).1, ((hb _).1 hm).2,fun k hk hks hP => hm' k ((hb _).2 ⟨hks,hP⟩) hk⟩
lemma indLemma (Z : modelsZF E) (s : M) (tr : isTransitiveSet E s) (P : M → Prop) (hs : ∃ b, ∀ x, E x b ↔ E x s ∧ ¬ P x) (step : ∀ x, E x s → (∀ y, E y x → P y) → P x) : ∀ x, E x s → P x := by
  classical
  by_contra! hn
  obtain ⟨m,hm,hp,hmin⟩ := minLemma Z s _ hs hn
  exact hp (step _ hm fun y hy => not_not.mp (hmin y hy (tr _ _ hy hm)))
lemma cmpStep (Z : modelsZF E) {d : M} (hd : ord E d) (x : M) (hx : E x d)
    (ih : ∀ z, E z x → ∀ y, E y d → cmp E z y) : ∀ y, E y d → cmp E x y := by
  classical
  intro y hy
  by_cases h : sub E x y
  · by_cases h' : sub E y x
    · exact Or.inr (Or.inl (Z.1 _ _ fun z => ⟨h z,h' z⟩))
    have he : ∃ z, E z y ∧ ¬E z x := by simpa [sub, not_forall] using h'
    obtain ⟨m,hm,hmx,hmin⟩ := minLemma Z y (fun z => ¬E z x) (separate Z y _) he
    suffices x = m by simp [this,cmp,hm]
    apply Z.1
    intro z
    refine ⟨fun hz => ?_,fun hz => by simpa using hmin _ hz (hd.2 _ hy _ _ hz hm)⟩
    rcases ih z hz m (hd.1 _ _ hm hy) with h | h | h
    · exact h
    · exact (hmx (h ▸ hz)).elim
    · exact (hmx (hd.2 _ hx _ _ h hz)).elim
  have he : ∃ z, E z x ∧ ¬E z y := by simpa [sub, not_forall] using h
  obtain ⟨z,hz,hzy⟩ := he
  rcases ih z hz y hy with h | h | h
  · contradiction
  · exact Or.inr (Or.inr (h ▸ hz))
  · exact Or.inr (Or.inr (hd.2 _ hx _ _ h hz))
lemma classify {d i : M} (hd : ord E d) (hi : E i d) (cmpd : ∀ x, E x d → ∀ y, E y d → cmp E x y) : isEmptySet E i ∨ (∃ k, isSuccessorSet E k i ∧ E k i) ∨ isLimitOrdinal E i := by
  classical
  by_cases h : isEmptySet E i
  · exact Or.inl h
  by_cases hm : ∀ x, E x i → ∃ y, E y i ∧ E x y
  · exact Or.inr (Or.inr ⟨hd.2 _ hi, fun y hy => hd.2 _ (hd.1 _ _ hy hi), by simpa [isEmptySet] using h, hm⟩)
  push_neg at hm
  obtain ⟨k,hk,hn⟩ := hm
  refine Or.inr (Or.inl ⟨k, fun x => ⟨fun hxi => ?_, ?_⟩, hk⟩)
  · rcases cmpd x (hd.1 _ _ hxi hi) k (hd.1 _ _ hk hi) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn x hxi h).elim
  · rintro (h|rfl)
    · exact hd.2 _ hi _ _ h hk
    · exact hk

def stage (E : M → M → Prop) (a f u : M) := ∃ k, E k a ∧ graphValue E f k u
structure Levels (E : M → M → Prop) (v a f : M) : Prop where
  cover : ∀ x, E x v ↔ ∃ u, stage E a f u ∧ E x u
  up : ∀ u, stage E a f u → ∃ s, stage E a f s ∧ isPowerSet E u s
  chain : ∀ u, stage E a f u → ∀ s, stage E a f s → sub E u s ∨ sub E s u

def good (E : M → M → Prop) (f i : M) := ∀ u, graphValue E f i u → isTransitiveSet E u ∧ ∀ k, E k i → ∀ t, graphValue E f k t → E t u
lemma goodStep {d f i : M} (tr : isTransitiveSet E d) (hi : E i d)
    (cases : isEmptySet E i ∨ (∃ k, isSuccessorSet E k i ∧ E k i) ∨ isLimitOrdinal E i)
    (total : ∀ k, E k d → ∃! u, graphValue E f k u)
    (recurs : ∀ w, graphValue E f i w → (isEmptySet E i → isEmptySet E w) ∧ (∀ k u, E k d → isSuccessorSet E k i → graphValue E f k u → isPowerSet E u w) ∧ (isLimitOrdinal E i → ∀ x, E x w ↔ ∃ k u, E k i ∧ graphValue E f k u ∧ E x u))
    (ih : ∀ k, E k i → good E f k) : good E f i := by
  intro u gu
  obtain ⟨he,hp,hl⟩ := recurs u gu
  rcases cases with h | ⟨k,hs,hki⟩ | h
  · exact ⟨fun x y _ hy => (he h y hy).elim, fun k hk => (h k hk).elim⟩
  · have hkd := tr _ _ hki hi
    obtain ⟨s,hsg,uniq⟩ := total _ hkd
    have hps := hp _ _ hkd hs hsg
    obtain ⟨ht,hs'⟩ := ih k hki s hsg
    have htr : isTransitiveSet E u := fun x y hxy hyu => (hps x).2 (fun z hz => ht _ _ hz ((hps y).1 hyu x hxy))
    have self := (hps s).2 fun _ h => h
    refine ⟨htr,?_⟩
    intro j hj t gt
    rcases (hs j).1 hj with h | rfl
    · exact htr _ _ (hs' j h t gt) self
    · exact uniq t gt ▸ self
  · have hlim := hl h
    constructor
    · intro x y hxy hyu
      obtain ⟨k,s,hk,gs,hys⟩ := (hlim y).1 hyu
      exact (hlim x).2 ⟨k,s,hk,gs,(ih k hk s gs).1 _ _ hxy hys⟩
    · intro k hk t gt
      obtain ⟨j,hj,hkj⟩ := h.2.2.2 k hk
      obtain ⟨s,gs,_⟩ := total j (tr _ _ hj hi)
      exact (hlim t).2 ⟨j,s,hj,gs,(ih j hj s gs).2 k hkj t gt⟩
set_option maxHeartbeats 2000000 in
lemma levelsEx (Z : modelsZF E) {a v : M} (ha : isLimitOrdinal E a) (hv : isHierarchyLevel E a v) : ∃ f, Levels E v a f := by
  obtain ⟨d,f,hs,tot,_,gv,recurs⟩ := hv
  have hd : ord E d := by
    constructor
    · intro x y hxy hyd
      rcases (hs y).1 hyd with hy|rfl
      · exact (hs _).2 (Or.inl (ha.1 _ _ hxy hy))
      · exact (hs _).2 (Or.inl hxy)
    · intro y hyd
      rcases (hs y).1 hyd with hy|rfl
      · exact ha.2.1 y hy
      · exact ha.1
  have cp : ∀ x, E x d → ∀ y, E y d → cmp E x y := by
    apply indLemma Z d hd.1 (fun x => ∀ y, E y d → cmp E x y)
    · exact separate Z d _
    · exact cmpStep Z hd
  have gd : ∀ i, E i d → good E f i := by
    apply indLemma Z d hd.1 (good E f)
    · exact separate Z d _
    · exact fun i hi => goodStep hd.1 hi (classify hd hi cp) tot (fun w => recurs i w hi)
  have ad := (hs a).2 (Or.inr rfl)
  have inc (k) (hk : E k a) := (hs k).2 (Or.inl hk)
  refine ⟨f,?_,?_,?_⟩
  · intro x
    rw [(recurs a v ad gv).2.2 ha x]
    unfold stage
    grind
  · rintro u ⟨k,hk,gu⟩
    obtain ⟨i,hi,hki,hmin⟩ := minLemma Z a (fun j => E k j) (separate Z a _) (ha.2.2.2 k hk)
    obtain ⟨s,gs,_⟩ := tot i (inc i hi)
    refine ⟨s,⟨i,hi,gs⟩,(recurs i s (inc i hi) gs).2.1 k u (inc k hk) ?_ gu⟩
    rcases classify hd (inc i hi) cp with h | ⟨j,hj,hji⟩ | h
    · exact (h k hki).elim
    · rcases (hj k).1 hki with h | rfl
      · exact (hmin j hji (ha.1 _ _ hji hi) h).elim
      · exact hj
    · obtain ⟨j,hji,hkj⟩ := h.2.2.2 k hki
      exact (hmin j hji (ha.1 _ _ hji hi) hkj).elim
  · rintro u ⟨i,hi,gu⟩ s ⟨k,hk,gs⟩
    rcases cp i (inc i hi) k (inc k hk) with h | rfl | h
    · obtain ⟨trs,hks⟩ := gd k (inc k hk) s gs
      exact Or.inl (fun z hz => trs _ _ hz (hks i h u gu))
    · have eq := (tot i (inc i hi)).unique gu gs
      exact Or.inl (fun z hz => eq ▸ hz)
    · obtain ⟨tru,hiu⟩ := gd i (inc i hi) u gu
      exact Or.inr (fun z hz => tru _ _ hz (hiu k h s gs))
lemma Levels.closed {a f v : M} (L : Levels E v a f) (u : M) (hu : stage E a f u) (t : M) (ht : sub E t u) : E t v := by
  obtain ⟨s,hs,hp⟩ := L.up _ hu
  exact (L.cover t).2 ⟨s,hs,(hp _).2 ht⟩
lemma Levels.pair {a f v x y : M} (L : Levels E v a f) (Z : modelsZF E) (hx : E x v) (hy : E y v) : ∃ p, E p v ∧ isUnorderedPair E p x y := by
  obtain ⟨p,hp⟩ := Z.2.2.1 x y
  obtain ⟨s,hs,hxs⟩ := (L.cover x).1 hx
  obtain ⟨t,ht,hyt⟩ := (L.cover y).1 hy
  obtain ⟨u,hu,hxu,hyu⟩ : ∃ u, stage E a f u ∧ E x u ∧ E y u := by
    rcases L.chain s hs t ht with h|h
    · exact ⟨t,ht,h _ hxs,hyt⟩
    · exact ⟨s,hs,hxs,h _ hyt⟩
  exact ⟨p,L.closed u hu p (fun z hz => ((hp z).1 hz).elim (fun e => e ▸ hxu) (fun e => e ▸ hyu)),hp⟩

def adj (E : M → M → Prop) (t x y : M) := ∃ p, E p t ∧ isUnorderedPair E p x y
lemma pair_alt {s x y a b : M} (h : isUnorderedPair E s x y) (h' : isUnorderedPair E s a b) : x = a ∧ y = b ∨ x = b ∧ y = a := by
  have hh : ∀ z, (z = x ∨ z = y) ↔ (z = a ∨ z = b) := fun z => (h z).symm.trans (h' z)
  have := hh x; have := hh y; have := hh a; have := hh b; grind
lemma op_unique {s x y a b : M} (h : isOrderedPair E s x y) (h' : isOrderedPair E s a b) : x = a ∧ y = b := by
  obtain ⟨k,t,hs,ht,hst⟩ := h; obtain ⟨k',t',hs',ht',hst'⟩ := h'
  rcases pair_alt hst hst' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind [pair_alt]

variable {J : M → M → Prop} {v w : M} {j : M → M}
structure Maps (E J : M → M → Prop) (v w : M) (j : M → M) : Prop where
  graph : ∀ x, E x v → J x (j x)
  eqv : ∀ x y, J x y → j x = y
  maps : ∀ x, E x v → E (j x) w
  onto : ∀ y, E y w → ∃ x, E x v ∧ j x = y
  inj : ∀ x y, E x v → E y v → j x = j y → x = y
lemma asMap (hj : isBijectionGraph E J v w) : ∃ j, Maps E J v w j := by
  classical
  let j := fun x => if h : E x v then (hj.2.1 x h).exists.choose else v
  have h1 (x) (hx : E x v) : J x (j x) := by simpa [j,hx] using (hj.2.1 x hx).exists.choose_spec
  have h2 (x y) (hy : J x y) := (hj.2.1 x (hj.1 x y hy).1).unique (h1 _ (hj.1 x y hy).1) hy
  refine ⟨j,h1,h2,fun x hx => (hj.1 _ _ (h1 x hx)).2,?_,?_⟩
  · intro y hy; obtain ⟨x,hx,-⟩ := hj.2.2 y hy
    exact ⟨x,(hj.1 _ _ hx).1,h2 _ _ hx⟩
  · intro x y hx hy eq
    exact (hj.2.2 _ (hj.1 _ _ (h1 _ hx)).2).unique (h1 _ hx) (eq.symm ▸ h1 y hy)
def Forth (E J : M → M → Prop) := ∀ A : M, ∃ B : M, ∀ q : M, E q B ↔ ∃ p : M, E p A ∧ pairGraph E J p q
lemma unaryForth (Z : modelsZF E) (hf : Forth E J) (A : M) : ∃ b, ∀ y, E y b ↔ ∃ x, E x A ∧ J x y := by
  obtain ⟨s,hs⟩ := Z.2.2.2.2.1 A
  obtain ⟨t,ht⟩ := hf s
  obtain ⟨b,hb⟩ := Z.2.2.2.1 t
  refine ⟨b,fun y => (hb y).trans ?_⟩
  constructor
  · rintro ⟨q,hq,hy⟩
    obtain ⟨p,hp,m,n,u,v,hp',hmu,hnv,hq'⟩ := (ht q).mp hq
    obtain rfl | rfl := (hq' y).mp hy
    · exact ⟨m,(hs p).mp hp m ((hp' m).mpr (Or.inl rfl)),hmu⟩
    · exact ⟨n,(hs p).mp hp n ((hp' n).mpr (Or.inr rfl)),hnv⟩
  · rintro ⟨x,hx,hj⟩
    obtain ⟨p,hp⟩ := Z.2.2.1 x x
    obtain ⟨q,hq⟩ := Z.2.2.1 y y
    refine ⟨q,(ht q).mpr ⟨p,(hs p).mpr ?_,x,x,y,y,hp,hj,hj,hq⟩,(hq y).mpr (Or.inl rfl)⟩
    intro z hz; rcases (hp z).mp hz with rfl | rfl <;> exact hx
lemma pullGraph (H : Maps E J v w j) (Z : modelsZF E) (hb : ∀ A : M, ∃ B : M, ∀ p : M, E p B ↔ ∃ q : M, E q A ∧ pairGraph E J p q)
    (P : M → M → Prop) (sym : ∀ x y, P x y → P y x)
    (hs : ∀ s, ∃ A, ∀ p, E p A ↔ E p s ∧ ∃ x y, isUnorderedPair E p x y ∧ P x y) : ∃ B, ∀ x, E x v → ∀ y, E y v → (adj E B x y ↔ P (j x) (j y)) := by
  obtain ⟨s,hs'⟩ := Z.2.2.2.2.1 w
  obtain ⟨A,hA⟩ := hs s
  have law (x) (hx : E x w) (y) (hy : E y w) : adj E A x y ↔ P x y := by
    constructor
    · rintro ⟨p,hmem,hpair⟩
      obtain ⟨_,a,b,hp',h⟩ := (hA p).1 hmem
      rcases pair_alt hpair hp' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact sym _ _ h
    · intro h
      obtain ⟨p,hp'⟩ := Z.2.2.1 x y
      refine ⟨p,(hA p).2 ⟨(hs' p).2 ?_,x,y,hp',h⟩,hp'⟩
      intro z hz; rcases (hp' z).1 hz with rfl | rfl <;> assumption
  obtain ⟨B,hB⟩ := hb A
  refine ⟨B,?_⟩
  intro x hx y hy
  refine Iff.trans ?_ (law _ (H.maps _ hx) _ (H.maps _ hy))
  constructor
  · rintro ⟨p,hp,hp'⟩
    obtain ⟨q,hq,m,n,u,t,hmn,hmu,hnt,hut⟩ := (hB p).1 hp
    obtain rfl := H.eqv m u hmu
    obtain rfl := H.eqv n t hnt
    rcases pair_alt hp' hmn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨q,hq,hut⟩
    · exact ⟨q,hq,fun z => (hut z).trans or_comm⟩
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨p,hp⟩ := Z.2.2.1 x y
    exact ⟨p,(hB _).2 ⟨q,hq,x,y,j x,j y,hp,H.graph x hx,H.graph y hy,hq'⟩,hp⟩

def one (E : M → M → Prop) (p x : M) := ∀ z, E z p ↔ z = x
def mirror (E : M → M → Prop) (e p x : M) := ∃ s, one E s x ∧ isUnorderedPair E p e s
def side (E : M → M → Prop) (e : M) (R : M → M → Prop) (p q : M) := ∃ x y, one E p x ∧ mirror E e q y ∧ R x y
def sides (E : M → M → Prop) (e : M) (R : M → M → Prop) (p q : M) := side E e R p q ∨ side E e R q p
lemma oneUnique {s x y : M} (sx : one E s x) (sy : one E s y) : x = y := (sy x).1 ((sx x).2 rfl)
lemma notMirror {s x z e : M} (he : isEmptySet E e) (hs : one E s x) (hm : mirror E e s z) : False := by
  obtain ⟨k,hk,hp⟩ := hm
  have h1 := (hs e).1 ((hp e).2 (Or.inl rfl)); have h2 := (hs k).1 ((hp k).2 (Or.inr rfl))
  exact he z (h1 ▸ h2 ▸ (hk z).2 rfl)
lemma mirrorUnique {s x y e : M} (he : isEmptySet E e) (h : mirror E e s x) (h' : mirror E e s y) : x = y := by
  obtain ⟨k,hk,hp⟩ := h; obtain ⟨l,hl,hq⟩ := h'
  rcases (hq k).1 ((hp k).2 (Or.inr rfl)) with rfl | rfl
  · exact (he x ((hk x).2 rfl)).elim
  · exact oneUnique hk hl
lemma readSide {s p x e : M} (he : isEmptySet E e) (hs : one E s x) {R : M → M → Prop} : sides E e R s p ↔ ∃ y, mirror E e p y ∧ R x y := by
  constructor
  · rintro (⟨z,y,hz,hy,hr⟩ | ⟨z,y,hz,hy,hr⟩)
    · exact ⟨y,hy,oneUnique hs hz ▸ hr⟩
    · exact (notMirror he hs hy).elim
  · rintro ⟨y,hy,hr⟩; exact Or.inl ⟨x,y,hs,hy,hr⟩
def leftP (E : M → M → Prop) (x t : M) := ∃ y, isOrderedPair E t x y
def rightP (E : M → M → Prop) (x t : M) := ∃ y, isOrderedPair E t y x
def code (E : M → M → Prop) (v m l r k b c : M) := ∃ d, E d v ∧ adj E m k d ∧ adj E l b d ∧ adj E r c d
lemma codeLaw {m l r e : M} (he : isEmptySet E e)
    (H : ∀ z, E z v → ∃ d, E d v ∧ mirror E e (j d) z)
    (hm : ∀ k, E k v → ∀ d, E d v → (adj E m k d ↔ sides E e Eq (j k) (j d)))
    (hl : ∀ k, E k v → ∀ d, E d v → (adj E l k d ↔ sides E e (leftP E) (j k) (j d)))
    (hr : ∀ k, E k v → ∀ d, E d v → (adj E r k d ↔ sides E e (rightP E) (j k) (j d)))
    {k b c z x y : M} (hk : E k v) (hb : E b v) (hc : E c v) (hz : E z v)
    (sk : one E (j k) z) (sb : one E (j b) x) (sc : one E (j c) y) : code E v m l r k b c ↔ isOrderedPair E z x y := by
  constructor
  · rintro ⟨d,hd,d₁,d₂,d₃⟩
    obtain ⟨_,hz',rfl⟩ := (readSide he sk).1 ((hm k hk d hd).1 d₁)
    obtain ⟨z',hz'',y',hop⟩ := (readSide he sb).1 ((hl b hb d hd).1 d₂)
    obtain rfl := mirrorUnique he hz' hz''
    obtain ⟨z',hz'',x',hop'⟩ := (readSide he sc).1 ((hr c hc d hd).1 d₃)
    obtain rfl := mirrorUnique he hz' hz''
    obtain ⟨rfl,rfl⟩ := op_unique hop hop'
    exact hop
  · intro h
    obtain ⟨d,hd,hs⟩ := H z hz
    exact ⟨d,hd,(hm k hk d hd).2 ((readSide he sk).2 ⟨z,hs,rfl⟩),(hl b hb d hd).2 ((readSide he sb).2 ⟨z,hs,y,h⟩),(hr c hc d hd).2 ((readSide he sc).2 ⟨z,hs,x,h⟩)⟩
variable {B : M}
lemma coordEx (Z : modelsZF E) (hw : isPowerSet E v w) (H : Maps E J v w j) (sp : ∀ x, E x B ↔ E x v ∧ ∃ z, one E (j x) z) : ∃ c : M → M, (∀ b, E b B → E (c b) v ∧ one E (j b) (c b)) ∧ (∀ z, E z v → ∃ b, E b B ∧ c b = z) ∧ (∀ b d, E b B → E d B → c b = c d → b = d) := by
  classical
  have h (b : M) : ∃ z, E b B → one E (j b) z := by
    by_cases hb : E b B
    · obtain ⟨z,hz⟩ := ((sp b).1 hb).2; exact ⟨z,fun _ => hz⟩
    · exact ⟨v,fun h => (hb h).elim⟩
  choose c hc using h
  refine ⟨c,fun b hb => ⟨(hw _).1 (H.maps _ ((sp b).1 hb).1) _ ((hc b hb _).2 rfl),hc b hb⟩,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs⟩ := Z.2.2.1 z z
    have hp : one E s z := fun t => by simpa using hs t
    obtain ⟨b,hb,hj⟩ := H.onto s ((hw s).2 (fun t ht => (hp t).1 ht ▸ hz))
    have pp : one E (j b) z := hj ▸ hp
    have hb' := (sp b).2 ⟨hb,z,pp⟩
    exact ⟨b,hb', (pp _).1 ((hc b hb' _).2 rfl)⟩
  · intro b d hb hd eq
    exact H.inj b d ((sp b).1 hb).1 ((sp d).1 hd).1 (Z.1 _ _ fun t => (hc b hb t).trans (eq ▸ (hc d hd t).symm))
lemma rowLaws (Z : modelsZF E) (hw : isPowerSet E v w) (H : Maps E J v w j) (hB : sub E B v) {c : M → M} (hc : ∀ b, E b B → E (c b) v ∧ one E (j b) (c b)) (cs : ∀ z, E z v → ∃ b, E b B ∧ c b = z) (ci : ∀ b d, E b B → E d B → c b = c d → b = d)
    {F : M → M → Prop} (spec : ∀ x, E x v → ∀ b, E b B → (F x b ↔ ∃ t, E t (j x) ∧ E t (j b)))
    (image : ∀ A : M, ∃ s, ∀ z, E z s ↔ ∃ b, E b A ∧ J b z) :
    (∀ x, E x v → ∀ y, E y v → (∀ b, E b B → (F x b ↔ F y b)) → x = y) ∧
    (∀ t, sub E t B → ∃ x, E x v ∧ ∀ b, E b B → (F x b ↔ E b t)) := by
  have ev (x) (hx : E x v) (b) (hb : E b B) : F x b ↔ E (c b) (j x) := by
    rw [spec x hx b hb]; constructor
    · rintro ⟨t,ht,hb'⟩; exact ((hc b hb).2 t |>.1 hb') ▸ ht
    · exact fun h => ⟨_,h,((hc b hb).2 _).2 rfl⟩
  constructor
  · intro x hx y hy hr
    apply H.inj x y hx hy
    apply Z.1
    intro t
    by_cases ht : E t v
    · obtain ⟨b,hb,rfl⟩ := cs t ht
      exact (ev x hx b hb).symm.trans ((hr b hb).trans (ev y hy b hb))
    · exact iff_of_false (fun h => ht ((hw _).1 (H.maps x hx) _ h)) (fun h => ht ((hw _).1 (H.maps y hy) _ h))
  · intro t ht
    obtain ⟨s,hs⟩ := image t
    obtain ⟨u,hu⟩ := Z.2.2.2.1 s
    have sp (z) : E z u ↔ ∃ b, E b t ∧ c b = z := by
      rw [hu]; constructor
      · rintro ⟨q,hq,hz⟩
        obtain ⟨b,hb,hj⟩ := (hs q).1 hq
        obtain rfl := H.eqv _ _ hj
        exact ⟨b,hb,(((hc b (ht b hb)).2 z).1 hz).symm⟩
      · rintro ⟨b,hb,rfl⟩
        exact ⟨j b,(hs _).2 ⟨b,hb,H.graph b (hB b (ht b hb))⟩,((hc _ (ht _ hb)).2 _).2 rfl⟩
    have huw := (hw u).2 (fun z hz => by obtain ⟨b,hb,rfl⟩ := (sp z).1 hz; exact (hc _ (ht _ hb)).1)
    obtain ⟨x,hx,heq⟩ := H.onto u huw
    refine ⟨x,hx,?_⟩
    intro b hb
    rw [ev _ hx _ hb,heq,sp]
    constructor
    · rintro ⟨d,hd,eq⟩; exact ci d b (ht _ hd) hb eq ▸ hd
    · exact fun h => ⟨b,h,rfl⟩

def window (E : M → M → Prop) (a f b x : M) := ∃ u, stage E a f u ∧ ¬ E b u ∧ E x u
lemma windowSmall {a f b : M} (L : Levels E v a f) (hb : E b v) : ∃ u, stage E a f u ∧ ∀ x, window E a f b x → E x u := by
  obtain ⟨u,hu,hbu⟩ := (L.cover b).1 hb
  refine ⟨u,hu,?_⟩; rintro x ⟨s,hs,hbs,hxs⟩
  rcases L.chain s hs u hu with H | H
  · exact H x hxs
  · exact (hbs (H b hbu)).elim
lemma unbounded {a f : M} (L : Levels E v a f) (F : M → M → Prop)
    (inj : ∀ x, E x v → ∀ y, E y v → (∀ b, E b B → (F x b ↔ F y b)) → x = y)
    (sep : ∀ x, ∃ t, ∀ b, E b t ↔ E b B ∧ F x b)
    (diag : ∀ s, ∃ d, ∀ t, E t d ↔ E t s ∧ ∃ x, E x v ∧ ¬ E t x ∧ ∀ b, E b B → (F x b ↔ E b t))
    (u : M) (hu : stage E a f u) : ¬sub E B u := by
  intro h
  obtain ⟨s,hs,hp⟩ := L.up u hu
  obtain ⟨d,hd⟩ := diag s
  have hdv := L.closed s hs d fun z hz => ((hd z).1 hz).1
  obtain ⟨t,ht⟩ := sep d
  have hts := (hp t).2 fun z hz => h z ((ht z).1 hz).1
  have hr (b : M) (hb : E b B) : F d b ↔ E b t := ((ht b).trans (and_iff_right hb)).symm
  have neg : ¬E t d := by
    intro hh
    obtain ⟨_,x,hx,hn,hr'⟩ := (hd t).1 hh
    exact hn (inj d hdv x hx (fun b hb => (hr b hb).trans (hr' b hb).symm) ▸ hh)
  exact neg ((hd t).2 ⟨hts,d,hdv,neg,hr⟩)
lemma diagonalCore {a f : M} (L : Levels E v a f) (hB : sub E B v)
    (F : M → M → Prop) (C : M → M → M → Prop)
    (inj : ∀ x, E x v → ∀ y, E y v → (∀ b, E b B → (F x b ↔ F y b)) → x = y)
    (onto : ∀ t, sub E t B → ∃ x, E x v ∧ ∀ b, E b B → (F x b ↔ E b t))
    (cod : ∀ b, E b B → ∀ c, E c B → ∃ k, E k B ∧ C k b c)
    (uniq : ∀ k, E k B → ∀ b c b' c', E b B → E c B → E b' B → E c' B → C k b c → C k b' c' → b = b' ∧ c = c')
    (ext : ∀ x y, (∀ t, E t x ↔ E t y) → x = y) (hn : ∀ u, stage E a f u → ¬sub E B u)
    (s3 : ∀ u b, ∃ t, ∀ x, E x t ↔ E x u ∧ window E a f b x ∧ ¬∃ y, E y v ∧ E x y ∧ ∀ c, E c B → (F y c ↔ ∃ k, E k B ∧ C k b c ∧ F x k))
    (s4 : ∃ t, ∀ k, E k t ↔ E k B ∧ ∃ b c y, E b B ∧ E c B ∧ C k b c ∧ E y v ∧ F y c ∧ (∀ x, E x y ↔ window E a f b x ∧ ¬∃ z, E z v ∧ E x z ∧ ∀ d, E d B → (F z d ↔ ∃ l, E l B ∧ C l b d ∧ F x l))) : False := by
  classical
  obtain ⟨t,ht⟩ := s4
  obtain ⟨x,hx,hx'⟩ := onto t fun k hk => ((ht k).1 hk).1
  obtain ⟨u,hu,hxu⟩ := (L.cover x).1 hx
  obtain ⟨b,hb,hbu⟩ : ∃ b, E b B ∧ ¬E b u := by simpa [sub,not_forall] using hn u hu
  have hw : window E a f b x := ⟨u,hu,hbu,hxu⟩
  obtain ⟨s,hs,hs'⟩ := windowSmall L (hB b hb)
  obtain ⟨y,hy⟩ := s3 s b
  have hyv := L.closed s hs y fun z hz => ((hy z).1 hz).1
  have hyd (z : M) : E z y ↔ window E a f b z ∧ ¬∃ i, E i v ∧ E z i ∧ ∀ c, E c B → (F i c ↔ ∃ k, E k B ∧ C k b c ∧ F z k) := by rw [hy]; exact and_iff_right_of_imp fun h => hs' z h.1
  have row (c : M) (hc : E c B) : F y c ↔ ∃ k, E k B ∧ C k b c ∧ F x k := by
    constructor
    · intro hh
      obtain ⟨k,hk,hC⟩ := cod b hb c hc
      exact ⟨k,hk,hC,(hx' k hk).2 ((ht k).2 ⟨hk,b,c,y,hb,hc,hC,hyv,hh,hyd⟩)⟩
    · rintro ⟨k,hk,hC,hF⟩
      obtain ⟨_,b',c',y',hb',hc',hC',hyv',hF',hy'⟩ := (ht k).1 ((hx' k hk).1 hF)
      obtain ⟨rfl,rfl⟩ := uniq k hk b c b' c' hb hc hb' hc' hC hC'
      have := ext y y' fun z => (hyd z).trans (hy' z).symm
      rwa [this]
  have neg : ¬E x y := fun H => ((hyd x).1 H).2 ⟨y,hyv,H,row⟩
  apply neg ((hyd x).2 ⟨hw,?_⟩)
  rintro ⟨z,hz,hxz,hrow⟩
  have := inj z hz y hyv fun c hc => (hrow c hc).trans (row c hc).symm
  exact neg (this ▸ hxz)
end OMA.R405567

open OMA.R405567 OMA.S_mo_405567 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405567.main) := by
  rintro ⟨M,E,J,Z,⟨a,v,w,ha,hv,hw,hj⟩,hf,hb⟩
  obtain ⟨f,L⟩ := levelsEx Z ha hv
  obtain ⟨j,H⟩ := asMap hj
  let atom := fun p : M => ∃ z, one E p z
  obtain ⟨S,hS⟩ := pullGraph H Z hb (fun p q => atom p ∧ atom q) (fun _ _ h => ⟨h.2,h.1⟩) (fun s => separate Z s _)
  obtain ⟨B,hB⟩ := separate Z v (fun b => adj E S b b)
  have sp (x : M) : E x B ↔ E x v ∧ ∃ z, one E (j x) z := by
    rw [hB]; apply and_congr_right; intro hx; rw [hS x hx x hx]; simp [atom]
  have Bsub : sub E B v := fun x hx => ((sp x).1 hx).1
  obtain ⟨c,hc,cs,ci⟩ := coordEx Z hw H sp
  obtain ⟨i,hi⟩ := pullGraph H Z hb (fun p q => ∃ t, E t p ∧ E t q) (fun _ _ ⟨t,h₁,h₂⟩ => ⟨t,h₂,h₁⟩) (fun s => separate Z s _)
  obtain ⟨inj,onto⟩ := rowLaws Z hw H Bsub hc cs ci (F := adj E i) (fun x hx b h => hi x hx b (Bsub b h)) (unaryForth Z hf)
  obtain ⟨e,he⟩ := Z.2.1
  obtain ⟨x,hx,_⟩ := H.onto v ((hw v).2 fun _ h => h)
  obtain ⟨u,hu,_⟩ := (L.cover x).1 hx
  have hev := L.closed u hu e fun z hz => (he z hz).elim
  have mir (z : M) (hz : E z v) : ∃ d, E d v ∧ mirror E e (j d) z := by
    obtain ⟨s,hs,hp⟩ := L.pair Z hz hz
    obtain ⟨p,hp'⟩ := Z.2.2.1 e s
    have h : E p w := (hw p).2 fun t ht => ((hp' t).1 ht).elim (fun eq => eq ▸ hev) (fun eq => eq ▸ hs)
    obtain ⟨d,hd,eq⟩ := H.onto p h
    exact ⟨d,hd,s,(fun t => by simpa using hp t),eq ▸ hp'⟩
  obtain ⟨m,hm⟩ := pullGraph H Z hb (sides E e Eq) (fun _ _ => Or.symm) (fun s => separate Z s _)
  obtain ⟨l,hl⟩ := pullGraph H Z hb (sides E e (leftP E)) (fun _ _ => Or.symm) (fun s => separate Z s _)
  obtain ⟨r,hr⟩ := pullGraph H Z hb (sides E e (rightP E)) (fun _ _ => Or.symm) (fun s => separate Z s _)
  have law (k b d : M) (hk : E k B) (hb : E b B) (hd : E d B) := codeLaw he mir hm hl hr (Bsub _ hk) (Bsub _ hb) (Bsub _ hd) (hc _ hk).1 (hc _ hk).2 (hc _ hb).2 (hc _ hd).2
  apply diagonalCore L Bsub (adj E i) (code E v m l r) inj onto
  · intro b hb d hd
    obtain ⟨s,hs,h₁⟩ := L.pair Z (hc b hb).1 (hc b hb).1
    obtain ⟨t,ht,h₂⟩ := L.pair Z (hc b hb).1 (hc d hd).1
    obtain ⟨p,hp,h₃⟩ := L.pair Z hs ht
    obtain ⟨k,hk,eq⟩ := cs p hp
    exact ⟨k,hk,(law k b d hk hb hd).2 (eq ▸ ⟨s,t,h₁,h₂,h₃⟩)⟩
  · intro k hk b d b' d' hb hd hb' hd' h h'
    obtain ⟨eq,eq'⟩ := op_unique ((law k b d hk hb hd).1 h) ((law k b' d' hk hb' hd').1 h')
    exact ⟨ci _ _ hb hb' eq,ci _ _ hd hd' eq'⟩
  · exact Z.1
  · exact unbounded L (adj E i) inj (fun _ => separate Z B _) (fun s => separate Z s _)
  · exact fun u _ => separate Z u _
  · exact separate Z B _