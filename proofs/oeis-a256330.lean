import OMAStatements.S_oeis_a256330

-- Problem: A256330: Number of H&S Family matchings on n edges.
-- Upstream: formal-conjectures statements/oeis-a256330.lean:0 (declaration OMA.S_oeis_a256330.main)
-- Credit: @manolosake (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace A256330P
open OMA.S_oeis_a256330

section General
variable {α : Type*} [LinearOrder α]

def Cr (p : Equiv.Perm α) (i j : α) : Prop :=
  (i < j ∧ j < p i ∧ p i < p j) ∨ (j < i ∧ i < p j ∧ p j < p i)

def Inv (p : Equiv.Perm α) : Prop := ∀ i, p (p i) = i ∧ p i ≠ i

def Good (p : Equiv.Perm α) : Prop :=
  Inv p ∧ ∃ c : α → Bool, ∀ i j, Cr p i j → c i ≠ c j

def cg (p : Equiv.Perm α) : SimpleGraph {i : α // i < p i} where
  Adj i j := Cr p i.val j.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => Or.elim h (fun t => lt_irrefl _ t.1) (fun t => lt_irrefl _ t.1)⟩

lemma cr_symm {p : Equiv.Perm α} {i j : α} (h : Cr p i j) : Cr p j i := Or.symm h

lemma isMatching_iff {n : ℕ} (p : Equiv.Perm (Ends n)) : IsMatching p ↔ Good p := Iff.rfl

lemma crossingGraph_eq {n : ℕ} (p : Equiv.Perm (Ends n)) : crossingGraph p = cg p := rfl

variable {β : Type*} [LinearOrder β]

lemma pc_apply (e : α ≃o β) (p : Equiv.Perm α) (x : β) :
    e.toEquiv.permCongr p x = e (p (e.symm x)) := rfl

lemma cr_conj (e : α ≃o β) (p : Equiv.Perm α) (i j : α) :
    Cr (e.toEquiv.permCongr p) (e i) (e j) ↔ Cr p i j := by
  simp only [Cr, pc_apply, OrderIso.symm_apply_apply, OrderIso.lt_iff_lt]

lemma cr_conj' (e : α ≃o β) (p : Equiv.Perm α) (x y : β) :
    Cr (e.toEquiv.permCongr p) x y ↔ Cr p (e.symm x) (e.symm y) := by
  rw [← cr_conj e p, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

lemma inv_conj (e : α ≃o β) (p : Equiv.Perm α) : Inv (e.toEquiv.permCongr p) ↔ Inv p := by
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h (e i)
    simp only [pc_apply, OrderIso.symm_apply_apply] at h1 h2
    exact ⟨e.injective h1, fun h => h2 (by rw [h])⟩
  · intro h x
    obtain ⟨h1, h2⟩ := h (e.symm x)
    simp only [pc_apply, OrderIso.symm_apply_apply]
    refine ⟨by rw [h1, OrderIso.apply_symm_apply], fun h => h2 ?_⟩
    have := congrArg e.symm h
    simpa using this

lemma good_conj (e : α ≃o β) (p : Equiv.Perm α) : Good (e.toEquiv.permCongr p) ↔ Good p := by
  unfold Good
  rw [inv_conj]
  constructor
  · rintro ⟨hi, c, hc⟩
    refine ⟨hi, c ∘ e, fun i j h => hc _ _ ((cr_conj e p i j).2 h)⟩
  · rintro ⟨hi, c, hc⟩
    refine ⟨hi, c ∘ e.symm, fun x y h => hc _ _ ((cr_conj' e p x y).1 h)⟩

/-- The crossing graphs of conjugate matchings are isomorphic. -/
def cgIso (e : α ≃o β) (p : Equiv.Perm α) : cg p ≃g cg (e.toEquiv.permCongr p) where
  toFun i := ⟨e i.1, by rw [pc_apply, OrderIso.symm_apply_apply, e.lt_iff_lt]; exact i.2⟩
  invFun x := ⟨e.symm x.1, by
    have := x.2
    rw [pc_apply] at this
    rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]; exact this⟩
  left_inv i := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_rel_iff' := by
    intro a b
    exact cr_conj e p a.1 b.1

lemma card_good_congr (e : α ≃o β) :
    Nat.card {p : Equiv.Perm α // Good p} = Nat.card {q : Equiv.Perm β // Good q} :=
  Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.permCongr) (fun p => (good_conj e p).symm))

lemma card_conn_congr (e : α ≃o β) :
    Nat.card {p : Equiv.Perm α // Good p ∧ (cg p).Connected} =
      Nat.card {q : Equiv.Perm β // Good q ∧ (cg q).Connected} :=
  Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.permCongr) (fun p => by
    rw [good_conj, (cgIso e p).connected_iff]))

end General


section Core
variable {α : Type*} [LinearOrder α] (a0 : α)

/-- `i` is a left endpoint reachable from the chord at `a0` in the crossing graph. -/
def Rch (p : Equiv.Perm α) (i : α) : Prop :=
  ∃ (h0 : a0 < p a0) (h : i < p i), (cg p).Reachable ⟨a0, h0⟩ ⟨i, h⟩

lemma lt_of_ne_inv {p : Equiv.Perm α} (hp : Inv p) {i : α} (hlt : ¬ i < p i) : p i < i :=
  lt_of_le_of_ne (not_lt.1 hlt) (hp i).2

/-- One crossing step keeps a chord inside the chord of `j`, if it does not cross `j`. -/
lemma inside_step {p : Equiv.Perm α} (hp : Inv p) {j u v : α}
    (hju : j < u ∧ p u < p j) (huv : Cr p u v) (hjv : ¬ Cr p j v) (hvj : ¬ Cr p v j)
    (hvl : v < p v) (hvne : v ≠ j) : j < v ∧ p v < p j := by
  have hpvne : p v ≠ p j := fun h => hvne (p.injective h)
  rcases huv with h | h
  · -- u < v < p u < p v
    have hjv1 : j < v := lt_trans hju.1 h.1
    have hvpj : v < p j := lt_trans h.2.1 hju.2
    refine ⟨hjv1, lt_of_le_of_ne (not_lt.1 fun hc => hjv (Or.inl ⟨hjv1, hvpj, hc⟩)) hpvne⟩
  · -- v < u < p v < p u
    have hpv1 : j < p v := lt_trans hju.1 h.2.1
    have hpv2 : p v < p j := lt_trans h.2.2 hju.2
    refine ⟨?_, hpv2⟩
    rcases lt_trichotomy v j with hc | hc | hc
    · exact absurd (Or.inl ⟨hc, hpv1, hpv2⟩) hvj
    · exact absurd hc hvne
    · exact hc

lemma adj_rch {p : Equiv.Perm α} {s j : α} (hs : Rch a0 p s) (hj : j < p j)
    (hc : Cr p s j ∨ Cr p j s) : Rch a0 p j := by
  obtain ⟨h0, hsl, hr⟩ := hs
  refine ⟨h0, hj, hr.trans ?_⟩
  have hadj : (cg p).Adj ⟨s, hsl⟩ ⟨j, hj⟩ := by
    rcases hc with hc | hc
    · exact hc
    · exact cr_symm hc
  exact hadj.reachable

/-- A chord that is not reachable from `a0` encloses no reachable chord. -/
lemma encl {p : Equiv.Perm α} (hp : Inv p) (ha0 : ∀ x, a0 ≤ x) {j : α} (hj : j < p j)
    (hnr : ¬ Rch a0 p j) {s : α} (hs : Rch a0 p s) (hin : j < s ∧ p s < p j) : False := by
  obtain ⟨h0, hsl, hreach⟩ := hs
  have key : ∀ w, Relation.ReflTransGen (cg p).Adj ⟨s, hsl⟩ w → j < w.1 ∧ p w.1 < p j := by
    intro w hw
    induction hw with
    | refl => exact hin
    | @tail b c hsb hbc ih =>
      have hrc : (cg p).Reachable ⟨a0, h0⟩ c :=
        hreach.trans ((SimpleGraph.reachable_iff_reflTransGen _ _).2 (hsb.tail hbc))
      have hrc' : Rch a0 p c.1 := ⟨h0, c.2, hrc⟩
      have hjc : ¬ Cr p j c.1 := fun h => hnr (adj_rch a0 hrc' hj (Or.inr h))
      have hcj : ¬ Cr p c.1 j := fun h => hnr (adj_rch a0 hrc' hj (Or.inl h))
      have hne : c.1 ≠ j := fun h => hnr (h ▸ hrc')
      exact inside_step hp ih hbc hjc hcj c.2 hne
  have h := key ⟨a0, h0⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hreach.symm)
  exact absurd (ha0 j) (not_le.2 h.1)

/-- No endpoint of a reachable chord lies strictly inside a non-reachable chord. -/
lemma no_inside {p : Equiv.Perm α} (hp : Inv p) (ha0 : ∀ x, a0 ≤ x) {j : α} (hj : j < p j)
    (hnr : ¬ Rch a0 p j) {s : α} (hs : Rch a0 p s) {x : α} (hx : x = s ∨ x = p s)
    (h1 : j < x) (h2 : x < p j) : False := by
  have hsl : s < p s := hs.2.1
  have hsj : s ≠ j := fun h => hnr (h ▸ hs)
  have hpsne : p s ≠ p j := fun h => hsj (p.injective h)
  rcases hx with rfl | rfl
  · by_cases hc : p j < p x
    · exact hnr (adj_rch a0 hs hj (Or.inr (Or.inl ⟨h1, h2, hc⟩)))
    · exact encl a0 hp ha0 hj hnr hs ⟨h1, lt_of_le_of_ne (not_lt.1 hc) hpsne⟩
  · rcases lt_trichotomy s j with hc | hc | hc
    · exact hnr (adj_rch a0 hs hj (Or.inl (Or.inl ⟨hc, h1, h2⟩)))
    · exact hsj hc
    · exact encl a0 hp ha0 hj hnr hs ⟨hc, h2⟩

end Core

section Blocks
variable {α : Type*} [LinearOrder α]
open Classical

noncomputable def Eset [Fintype α] (a0 : α) (p : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun x => Rch a0 p x ∨ Rch a0 p (p x))

/-- The block of `x`: `⊥` on `E`, otherwise the largest element of `E` below `x`. -/
noncomputable def blk (E : Finset α) (x : α) : WithBot α :=
  if x ∈ E then ⊥ else (E.filter (· < x)).max

variable {E : Finset α} {a0 : α}

lemma blk_of_mem {x : α} (hx : x ∈ E) : blk E x = ⊥ := by simp [blk, hx]

lemma blk_of_not_mem {x : α} (hx : x ∉ E) : blk E x = (E.filter (· < x)).max := by
  simp [blk, hx]

lemma blk_ne_bot (hE : a0 ∈ E) (ha0 : ∀ x, a0 ≤ x) {x : α} (hx : x ∉ E) : blk E x ≠ ⊥ := by
  rw [blk_of_not_mem hx]
  intro h
  rw [Finset.max_eq_bot] at h
  have hlt : a0 < x := lt_of_le_of_ne (ha0 x) (fun h' => hx (h' ▸ hE))
  have : a0 ∈ E.filter (· < x) := Finset.mem_filter.2 ⟨hE, hlt⟩
  rw [h] at this
  simp at this

lemma blk_eq_bot_iff (hE : a0 ∈ E) (ha0 : ∀ x, a0 ≤ x) {x : α} : blk E x = ⊥ ↔ x ∈ E :=
  ⟨fun h => by_contra fun hx => blk_ne_bot hE ha0 hx h, blk_of_mem⟩

lemma blk_coe {x y : α} (h : blk E x = (y : WithBot α)) :
    x ∉ E ∧ y ∈ E ∧ y < x ∧ ∀ e ∈ E, e < x → e ≤ y := by
  by_cases hx : x ∈ E
  · rw [blk_of_mem hx] at h; exact absurd h (WithBot.bot_ne_coe)
  rw [blk_of_not_mem hx] at h
  have hm := Finset.mem_of_max h
  rw [Finset.mem_filter] at hm
  refine ⟨hx, hm.1, hm.2, fun e he hex => ?_⟩
  have := Finset.le_max (Finset.mem_filter.2 ⟨he, hex⟩ : e ∈ E.filter (· < x))
  rw [h] at this
  exact WithBot.coe_le_coe.1 this

lemma blk_mono {x z : α} (hx : x ∉ E) (hz : z ∉ E) (hxz : x ≤ z) : blk E x ≤ blk E z := by
  rw [blk_of_not_mem hx, blk_of_not_mem hz]
  apply Finset.max_mono
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, lt_of_lt_of_le he.2 hxz⟩

lemma blk_congr {x z : α} (hx : x ∉ E) (hz : z ∉ E) (h : ∀ e ∈ E, e < x ↔ e < z) :
    blk E x = blk E z := by
  rw [blk_of_not_mem hx, blk_of_not_mem hz]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, h1⟩; exact ⟨he, (h e he).1 h1⟩
  · rintro ⟨he, h1⟩; exact ⟨he, (h e he).2 h1⟩

/-- No element of `E` lies between two elements of the same gap. -/
lemma not_between (hE : a0 ∈ E) (ha0 : ∀ x, a0 ≤ x) {x z e : α} (hx : x ∉ E) (hz : z ∉ E)
    (hb : blk E x = blk E z) (he : e ∈ E) (h1 : x < e) (h2 : e < z) : False := by
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 (blk_ne_bot hE ha0 hz)
  have hy' := blk_coe hy.symm
  have hyx := blk_coe (hb.trans hy.symm)
  have := hy'.2.2.2 e he h2
  exact absurd (lt_trans (lt_of_le_of_lt this hyx.2.2.1) h1) (lt_irrefl _)

/-- Block preserving matchings have no crossings between different blocks. -/
lemma blk_of_cr (hE : a0 ∈ E) (ha0 : ∀ x, a0 ≤ x) {p : Equiv.Perm α}
    (hpb : ∀ x, blk E (p x) = blk E x) {i j : α} (h : Cr p i j) : blk E i = blk E j := by
  have mem_p : ∀ x, x ∈ E ↔ p x ∈ E := fun x => by
    rw [← blk_eq_bot_iff hE ha0, ← blk_eq_bot_iff hE ha0, hpb]
  -- the generic case, `a < b < p a < p b`
  have gen : ∀ a b, a < b → b < p a → p a < p b → blk E a = blk E b := by
    intro a b h1 h2 h3
    by_cases ha : a ∈ E
    · by_cases hb : b ∈ E
      · rw [blk_of_mem ha, blk_of_mem hb]
      · exact (not_between hE ha0 hb ((mem_p b).not.1 hb) (hpb b).symm ((mem_p a).1 ha)
          h2 h3).elim
    · by_cases hb : b ∈ E
      · exact (not_between hE ha0 ha ((mem_p a).not.1 ha) (hpb a).symm hb h1 h2).elim
      · exact le_antisymm (blk_mono ha hb h1.le)
          ((blk_mono hb ((mem_p a).not.1 ha) h2.le).trans (hpb a).le)
  rcases h with h | h
  · exact gen i j h.1 h.2.1 h.2.2
  · exact (gen j i h.1 h.2.1 h.2.2).symm

end Blocks

section EsetProps
variable {α : Type*} [LinearOrder α] [Fintype α] {a0 : α}
open Classical

lemma mem_Eset {p : Equiv.Perm α} {x : α} : x ∈ Eset a0 p ↔ Rch a0 p x ∨ Rch a0 p (p x) := by
  simp [Eset]

lemma a0_lt (ha0 : ∀ x, a0 ≤ x) {p : Equiv.Perm α} (hp : Inv p) : a0 < p a0 :=
  lt_of_le_of_ne (ha0 _) (hp a0).2.symm

lemma a0_mem (ha0 : ∀ x, a0 ≤ x) {p : Equiv.Perm α} (hp : Inv p) : a0 ∈ Eset a0 p :=
  mem_Eset.2 (Or.inl ⟨a0_lt ha0 hp, a0_lt ha0 hp, SimpleGraph.Reachable.refl _⟩)

lemma Eset_p {p : Equiv.Perm α} (hp : Inv p) {x : α} : p x ∈ Eset a0 p ↔ x ∈ Eset a0 p := by
  rw [mem_Eset, mem_Eset, (hp x).1, or_comm]

lemma Eset_cases {p : Equiv.Perm α} (hp : Inv p) {e : α} (he : e ∈ Eset a0 p) :
    ∃ s, Rch a0 p s ∧ (e = s ∨ e = p s) := by
  rcases mem_Eset.1 he with h | h
  · exact ⟨e, h, Or.inl rfl⟩
  · exact ⟨p e, h, Or.inr (hp e).1.symm⟩

lemma pb_of_Eset (ha0 : ∀ x, a0 ≤ x) {p : Equiv.Perm α} (hp : Inv p) (x : α) :
    blk (Eset a0 p) (p x) = blk (Eset a0 p) x := by
  by_cases hx : x ∈ Eset a0 p
  · rw [blk_of_mem hx, blk_of_mem (Eset_p hp |>.2 hx)]
  have hpx : p x ∉ Eset a0 p := fun h => hx ((Eset_p hp).1 h)
  have hnx : ¬ Rch a0 p x := fun h => hx (mem_Eset.2 (Or.inl h))
  have hnpx : ¬ Rch a0 p (p x) := fun h => hx (mem_Eset.2 (Or.inr h))
  refine (blk_congr hx hpx ?_).symm
  intro e he
  obtain ⟨s, hs, hes⟩ := Eset_cases hp he
  have hex : e ≠ x := fun h => hx (h ▸ he)
  have hepx : e ≠ p x := fun h => hpx (h ▸ he)
  rcases lt_or_gt_of_ne (hp x).2 with hlt | hlt
  · -- p x < x : the chord is (p x, x)
    have hj : p x < p (p x) := by rw [(hp x).1]; exact hlt
    have := fun h1 h2 => no_inside a0 hp ha0 hj hnpx hs hes h1 (by rw [(hp x).1]; exact h2)
    constructor
    · intro h
      by_contra h'
      exact this (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hepx)) h
    · intro h; exact lt_trans h hlt
  · -- x < p x
    have := fun h1 h2 => no_inside a0 hp ha0 hlt hnx hs hes h1 h2
    constructor
    · intro h; exact lt_trans h hlt
    · intro h
      by_contra h'
      exact this (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hex)) h

end EsetProps

section BlockEquiv
variable {α ι : Type*}

/-- Block preserving permutations are products of permutations of the blocks. -/
def blockEquiv (f : α → ι) :
    {p : Equiv.Perm α // ∀ x, f (p x) = f x} ≃ ∀ i, Equiv.Perm {x // f x = i} where
  toFun p i := p.1.subtypePerm (fun x => by rw [p.2 x])
  invFun σ := ⟨(Equiv.sigmaFiberEquiv f).permCongr (Equiv.Perm.sigmaCongrRight σ),
    fun x => (σ (f x) ⟨x, rfl⟩).2⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    rfl
  right_inv σ := by
    funext i
    ext ⟨x, hx⟩
    subst hx
    rfl

lemma blockEquiv_apply (f : α → ι) (p : {p : Equiv.Perm α // ∀ x, f (p x) = f x}) (i : ι)
    (x : {x // f x = i}) : (blockEquiv f p i x).1 = p.1 x.1 := rfl

lemma card_blocks [Fintype ι] (f : α → ι) (Q : Equiv.Perm α → Prop)
    (R : ∀ i, Equiv.Perm {x // f x = i} → Prop)
    (hQR : ∀ p : {p : Equiv.Perm α // ∀ x, f (p x) = f x},
      Q p.1 ↔ ∀ i, R i (blockEquiv f p i)) :
    Nat.card {p : Equiv.Perm α // (∀ x, f (p x) = f x) ∧ Q p} =
      ∏ i, Nat.card {σ // R i σ} := by
  rw [← Nat.card_pi]
  apply Nat.card_congr
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((Equiv.subtypeEquiv (blockEquiv f) hQR).trans Equiv.subtypePiEquivPi)

variable [LinearOrder α]

lemma cr_restr {P : α → Prop} (p : Equiv.Perm α) (h : ∀ x, P (p x) ↔ P x) (a b : {x // P x}) :
    Cr (p.subtypePerm h) a b ↔ Cr p a.1 b.1 := by
  simp only [Cr, ← Subtype.coe_lt_coe, Equiv.Perm.subtypePerm_apply]

lemma cr_block (f : α → ι) (p : {p : Equiv.Perm α // ∀ x, f (p x) = f x}) (b : ι)
    (x y : {x // f x = b}) : Cr (blockEquiv f p b) x y ↔ Cr p.1 x.1 y.1 :=
  cr_restr p.1 (fun z => by rw [p.2 z]) x y

lemma good_iff_blocks (f : α → ι) (p : {p : Equiv.Perm α // ∀ x, f (p x) = f x})
    (hcr : ∀ i j, Cr p.1 i j → f i = f j) :
    Good p.1 ↔ ∀ b, Good (blockEquiv f p b) := by
  constructor
  · rintro ⟨hi, c, hc⟩ b
    refine ⟨fun x => ⟨Subtype.ext (hi x.1).1, fun h => (hi x.1).2 (congrArg Subtype.val h)⟩,
      fun x => c x.1, fun x y h => hc _ _ ?_⟩
    exact (cr_block f p b x y).1 h
  · intro h
    choose hi c hc using h
    refine ⟨fun x => ?_, fun x => c (f x) ⟨x, rfl⟩, fun x y hxy => ?_⟩
    · have h1 := hi (f x) ⟨x, rfl⟩
      exact ⟨congrArg Subtype.val h1.1, fun h => h1.2 (Subtype.ext h)⟩
    · have hfx := hcr x y hxy
      have key : ∀ b (hx : f x = b) (hy : f y = b), c b ⟨x, hx⟩ ≠ c b ⟨y, hy⟩ := by
        intro b hx hy
        exact hc b _ _ ((cr_block f p b ⟨x, hx⟩ ⟨y, hy⟩).2 hxy)
      have := key (f x) rfl hfx.symm
      have hy' : ∀ b (hy : f y = b), c (f y) ⟨y, rfl⟩ = c b ⟨y, hy⟩ := by
        intro b hy; subst hy; rfl
      intro hc'
      apply this
      simp only at hc'
      rw [hc', hy' (f x) hfx.symm]

end BlockEquiv

section Conn
variable {α : Type*} [LinearOrder α] [Fintype α] {a0 : α} (ha0 : ∀ x, a0 ≤ x)
  {E : Finset α} (hE : a0 ∈ E)
open Classical

/-- The restriction of a block preserving matching to the block `E`. -/
noncomputable abbrev rE (p : {p : Equiv.Perm α // ∀ x, blk E (p x) = blk E x}) :=
  blockEquiv (blk E) p ⊥

lemma rE_lt (p : {p : Equiv.Perm α // ∀ x, blk E (p x) = blk E x})
    (x : {x // blk E x = ⊥}) : x < rE p x ↔ x.1 < p.1 x.1 := by
  rw [← Subtype.coe_lt_coe, blockEquiv_apply]

include ha0 hE in
lemma reach_lift (p : {p : Equiv.Perm α // ∀ x, blk E (p x) = blk E x}) (hp : Inv p.1)
    (w : {i : α // i < p.1 i}) (hw : (cg p.1).Reachable ⟨a0, a0_lt ha0 hp⟩ w) :
    ∃ (hb : blk E w.1 = ⊥) (hl : (⟨w.1, hb⟩ : {x // blk E x = ⊥}) < rE p ⟨w.1, hb⟩),
      (cg (rE p)).Reachable ⟨⟨a0, blk_of_mem hE⟩, (rE_lt p _).2 (a0_lt ha0 hp)⟩
        ⟨⟨w.1, hb⟩, hl⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hw
  induction hw with
  | refl => exact ⟨blk_of_mem hE, (rE_lt p _).2 (a0_lt ha0 hp), SimpleGraph.Reachable.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hbl, hr⟩ := ih
    have hc : blk E c.1 = ⊥ := (blk_of_cr hE ha0 p.2 hbc).symm.trans hb
    refine ⟨hc, (rE_lt p _).2 c.2, hr.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    show Cr (rE p) ⟨b.1, hb⟩ ⟨c.1, hc⟩
    exact (cr_block _ p ⊥ _ _).2 hbc

/-- The inclusion of the crossing graph of the restriction. -/
noncomputable def incl (p : {p : Equiv.Perm α // ∀ x, blk E (p x) = blk E x}) : cg (rE p) →g cg p.1 where
  toFun v := ⟨v.1.1, (rE_lt p v.1).1 v.2⟩
  map_rel' h := (cr_block _ p ⊥ _ _).1 h

include ha0 hE in
lemma Eset_eq_iff (p : {p : Equiv.Perm α // ∀ x, blk E (p x) = blk E x}) (hp : Inv p.1) :
    Eset a0 p.1 = E ↔ (cg (rE p)).Connected := by
  have h0 := a0_lt ha0 hp
  set A0' : {b : {x // blk E x = ⊥} // b < rE p b} :=
    ⟨⟨a0, blk_of_mem hE⟩, (rE_lt p _).2 h0⟩ with hA0'
  constructor
  · intro hEq
    have hall : ∀ v, (cg (rE p)).Reachable A0' v := by
      rintro ⟨⟨s, hsB⟩, hsl⟩
      have hsl' : s < p.1 s := (rE_lt p _).1 hsl
      have hsE : s ∈ Eset a0 p.1 := by rw [hEq]; exact (blk_eq_bot_iff hE ha0).1 hsB
      have hrs : Rch a0 p.1 s := by
        rcases mem_Eset.1 hsE with h | h
        · exact h
        · exfalso
          have := h.2.1
          rw [(hp s).1] at this
          exact lt_asymm hsl' this
      obtain ⟨_, _, hr⟩ := hrs
      obtain ⟨hb, hl, hr'⟩ := reach_lift ha0 hE p hp ⟨s, hsl'⟩ hr
      exact hr'
    have : Nonempty {b : {x // blk E x = ⊥} // b < rE p b} := ⟨A0'⟩
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
  · intro hc
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Eset_cases hp hx
      obtain ⟨_, hsl, hr⟩ := hs
      obtain ⟨hb, _, _⟩ := reach_lift ha0 hE p hp ⟨s, hsl⟩ hr
      have hsE : s ∈ E := (blk_eq_bot_iff hE ha0).1 hb
      rcases hxs with rfl | rfl
      · exact hsE
      · exact (blk_eq_bot_iff hE ha0).1 ((p.2 s).trans hb)
    · intro hx
      have hxB : blk E x = ⊥ := blk_of_mem hx
      have hpxB : blk E (p.1 x) = ⊥ := (p.2 x).trans hxB
      rcases lt_or_gt_of_ne (hp x).2 with hlt | hlt
      · -- p x < x: the left endpoint is p x
        have hl : p.1 x < p.1 (p.1 x) := by rw [(hp x).1]; exact hlt
        have hr := (hc.preconnected A0' ⟨⟨p.1 x, hpxB⟩, (rE_lt p _).2 hl⟩).map (incl p)
        exact mem_Eset.2 (Or.inr ⟨h0, hl, hr⟩)
      · have hr := (hc.preconnected A0' ⟨⟨x, hxB⟩, (rE_lt p _).2 hlt⟩).map (incl p)
        exact mem_Eset.2 (Or.inl ⟨h0, hlt, hr⟩)

end Conn

section Assembly
variable {α : Type*} [LinearOrder α] [Fintype α] {a0 : α}
open Classical

lemma fiber_card (ha0 : ∀ x, a0 ≤ x) {E : Finset α} (hE : a0 ∈ E) :
    Nat.card {p : Equiv.Perm α // Good p ∧ Eset a0 p = E} =
      Nat.card {q : Equiv.Perm {x // blk E x = ⊥} // Good q ∧ (cg q).Connected} *
        ∏ y : α, Nat.card {r : Equiv.Perm {x // blk E x = (y : WithBot α)} // Good r} := by
  have e1 : {p : Equiv.Perm α // Good p ∧ Eset a0 p = E} ≃
      {p : Equiv.Perm α // (∀ x, blk E (p x) = blk E x) ∧ (Good p ∧ Eset a0 p = E)} :=
    Equiv.subtypeEquivRight (fun p => ⟨fun h => ⟨fun x => h.2 ▸ pb_of_Eset ha0 h.1.1 x, h⟩,
      fun h => h.2⟩)
  rw [Nat.card_congr e1]
  rw [card_blocks (blk E) _ (fun b σ => Good σ ∧ (b = ⊥ → (cg σ).Connected))]
  · refine (Fintype.prod_option (fun b : WithBot α => Nat.card {σ : Equiv.Perm {x // blk E x = b} //
      Good σ ∧ (b = ⊥ → (cg σ).Connected)})).trans ?_
    congr 1
    · exact Nat.card_congr (Equiv.subtypeEquivRight (fun σ =>
        ⟨fun h => ⟨h.1, h.2 rfl⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩))
    · apply Finset.prod_congr rfl
      intro y _
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun σ =>
        ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' WithBot.coe_ne_bot⟩⟩))
  · intro p
    have hcr := fun i j (h : Cr p.1 i j) => blk_of_cr hE ha0 p.2 h
    rw [good_iff_blocks (blk E) p hcr]
    constructor
    · rintro ⟨hg, hEq⟩ b
      refine ⟨hg b, fun hb => ?_⟩
      subst hb
      have hinv : Inv p.1 := ((good_iff_blocks (blk E) p hcr).2 hg).1
      exact (Eset_eq_iff ha0 hE p hinv).1 hEq
    · intro h
      refine ⟨fun b => (h b).1, ?_⟩
      have hinv : Inv p.1 := ((good_iff_blocks (blk E) p hcr).2 (fun b => (h b).1)).1
      exact (Eset_eq_iff ha0 hE p hinv).2 ((h ⊥).2 rfl)

lemma total (ha0 : ∀ x, a0 ≤ x) :
    Nat.card {p : Equiv.Perm α // Good p} =
      ∑ E ∈ Finset.univ.filter (fun E : Finset α => a0 ∈ E),
        Nat.card {p : Equiv.Perm α // Good p ∧ Eset a0 p = E} := by
  rw [Finset.sum_filter,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : {p : Equiv.Perm α // Good p} => Eset a0 p.1)),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs with h
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun p => Eset a0 p = E))
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨⟨p, hp⟩, hpE⟩
    exact h (hpE ▸ a0_mem ha0 hp.1)

end Assembly

section Sizes
open Classical

noncomputable def cntN (m : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin m) // Good p}
noncomputable def connN (m : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin m) // Good p ∧ (cg p).Connected}

lemma card_good_eq (X : Type*) [LinearOrder X] [Fintype X] :
    Nat.card {p : Equiv.Perm X // Good p} = cntN (Fintype.card X) :=
  (card_good_congr (Fintype.orderIsoFinOfCardEq X rfl)).symm

lemma card_conn_eq (X : Type*) [LinearOrder X] [Fintype X] :
    Nat.card {p : Equiv.Perm X // Good p ∧ (cg p).Connected} = connN (Fintype.card X) :=
  (card_conn_congr (Fintype.orderIsoFinOfCardEq X rfl)).symm

noncomputable def gsz {α : Type*} [LinearOrder α] [Fintype α] (E : Finset α) (y : α) : ℕ :=
  (Finset.univ.filter (fun x => blk E x = (y : WithBot α))).card

lemma general {α : Type*} [LinearOrder α] [Fintype α] {a0 : α} (ha0 : ∀ x, a0 ≤ x) :
    cntN (Fintype.card α) = ∑ E ∈ Finset.univ.filter (fun E : Finset α => a0 ∈ E),
      connN E.card * ∏ y : α, cntN (gsz E y) := by
  rw [← card_good_eq, total ha0]
  apply Finset.sum_congr rfl
  intro E hE
  rw [Finset.mem_filter] at hE
  rw [fiber_card ha0 hE.2, card_conn_eq]
  congr 1
  · congr 1
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [blk_eq_bot_iff hE.2 ha0]
  · apply Finset.prod_congr rfl
    intro y _
    rw [card_good_eq, Fintype.card_subtype]
    rfl

end Sizes

section Gaps
open Classical

lemma mem_iff_oe {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) {x : Fin m} :
    x ∈ E ↔ ∃ i, E.orderEmbOfFin h i = x := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin E h, Set.mem_range]

noncomputable def nxt {m r : ℕ} (E : Finset (Fin m)) (h : E.card = r) (j : Fin r) : ℕ :=
  if hj : j.val + 1 < r then (E.orderEmbOfFin h ⟨j.val + 1, hj⟩).val else m

lemma nxt_le {m r : ℕ} (E : Finset (Fin m)) (h : E.card = r) (j : Fin r) : nxt E h j ≤ m := by
  unfold nxt
  split_ifs
  · exact le_of_lt (Fin.isLt _)
  · exact le_rfl

lemma oe_lt_nxt {m r : ℕ} (E : Finset (Fin m)) (h : E.card = r) (j : Fin r) :
    (E.orderEmbOfFin h j).val < nxt E h j := by
  unfold nxt
  split_ifs with hj
  · have : j < (⟨j.val + 1, hj⟩ : Fin r) := by rw [Fin.lt_def]; simp
    exact Fin.lt_def.1 ((E.orderEmbOfFin h).strictMono this)
  · exact Fin.isLt _

lemma gap_iff {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (j : Fin r) (x : Fin m) :
    blk E x = ((E.orderEmbOfFin h j : Fin m) : WithBot (Fin m)) ↔
      E.orderEmbOfFin h j < x ∧ x.val < nxt E h j := by
  constructor
  · intro hb
    obtain ⟨hx, -, hlt, hmax⟩ := blk_coe hb
    refine ⟨hlt, ?_⟩
    unfold nxt
    split_ifs with hj
    · by_contra hc
      push_neg at hc
      rcases lt_or_eq_of_le hc with hc | hc
      · have h1 := hmax _ (Finset.orderEmbOfFin_mem E h _) (Fin.lt_def.2 hc)
        have h2 : j < (⟨j.val + 1, hj⟩ : Fin r) := by rw [Fin.lt_def]; simp
        exact absurd ((E.orderEmbOfFin h).strictMono h2) (not_lt.2 h1)
      · exact hx (by rw [← Fin.ext hc]; exact Finset.orderEmbOfFin_mem E h _)
    · exact x.isLt
  · rintro ⟨h1, h2⟩
    have hx : x ∉ E := by
      intro hxE
      obtain ⟨i, rfl⟩ := (mem_iff_oe h).1 hxE
      have hji : j < i := (E.orderEmbOfFin h).lt_iff_lt.1 h1
      unfold nxt at h2
      split_ifs at h2 with hj
      · have h3 : (⟨j.val + 1, hj⟩ : Fin r) ≤ i := by
          rw [Fin.le_def]; rw [Fin.lt_def] at hji; simp; omega
        exact absurd h2 (not_lt.2 (Fin.le_def.1 ((E.orderEmbOfFin h).le_iff_le.2 h3)))
      · rw [Fin.lt_def] at hji; have := i.isLt; omega
    rw [blk_of_not_mem hx]
    apply le_antisymm
    · apply Finset.max_le
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨i, rfl⟩ := (mem_iff_oe h).1 ha.1
      rw [WithBot.coe_le_coe]
      by_contra hc
      push_neg at hc
      have hji : j < i := (E.orderEmbOfFin h).lt_iff_lt.1 hc
      unfold nxt at h2
      split_ifs at h2 with hj
      · have h3 : (⟨j.val + 1, hj⟩ : Fin r) ≤ i := by
          rw [Fin.le_def]; rw [Fin.lt_def] at hji; simp; omega
        have h4 := Fin.le_def.1 ((E.orderEmbOfFin h).le_iff_le.2 h3)
        have h5 := Fin.lt_def.1 ha.2
        omega
      · rw [Fin.lt_def] at hji; have := i.isLt; omega
    · exact Finset.le_max (Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem E h j, h1⟩)

lemma card_window (m a b : ℕ) (hb : b ≤ m) :
    (Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val < b)).card = b - a - 1 := by
  have : (Finset.univ.filter (fun x : Fin m => a < x.val ∧ x.val < b)).map Fin.valEmbedding =
      Finset.Ioo a b := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ioo]

lemma gsz_oe {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (j : Fin r) :
    gsz E (E.orderEmbOfFin h j) = nxt E h j - (E.orderEmbOfFin h j).val - 1 := by
  unfold gsz
  rw [← card_window m (E.orderEmbOfFin h j).val (nxt E h j) (nxt_le E h j)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [gap_iff h j x, Fin.lt_def]

lemma gsz_of_not_mem {α : Type*} [LinearOrder α] [Fintype α] {E : Finset α} {y : α}
    (hy : y ∉ E) : gsz E y = 0 := by
  unfold gsz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  exact hy (blk_coe hx).2.1

lemma sum_gsz {α : Type*} [LinearOrder α] [Fintype α] {E : Finset α} {a0 : α} (hE : a0 ∈ E)
    (ha0 : ∀ x, a0 ≤ x) : ∑ y : α, gsz E y = Fintype.card α - E.card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := blk E) (s := Finset.univ)
    (t := Finset.univ) (fun x _ => Finset.mem_univ _)
  have h2 : (∑ b : WithBot α, (Finset.univ.filter (fun a => blk E a = b)).card) =
      (Finset.univ.filter (fun a => blk E a = ⊥)).card + ∑ y : α, gsz E y :=
    Fintype.sum_option (fun b : WithBot α => (Finset.univ.filter (fun a => blk E a = b)).card)
  have h3 : Finset.univ.filter (fun a => blk E a = ⊥) = E := by
    ext x
    simp [blk_eq_bot_iff hE ha0]
  rw [Finset.card_univ] at h1
  rw [h2, h3] at h1
  omega

lemma prod_oe {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) {M : Type*} [CommMonoid M]
    (F : Fin m → M) (hF : ∀ y ∉ E, F y = 1) :
    ∏ y, F y = ∏ j : Fin r, F (E.orderEmbOfFin h j) := by
  rw [← Finset.prod_subset (Finset.subset_univ E) (fun y _ hy => hF y hy)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ E h]
  rw [Finset.prod_map]
  rfl

lemma sum_oe {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r)
    (F : Fin m → ℕ) (hF : ∀ y ∉ E, F y = 0) :
    ∑ y, F y = ∑ j : Fin r, F (E.orderEmbOfFin h j) := by
  rw [← Finset.sum_subset (Finset.subset_univ E) (fun y _ hy => hF y hy)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ E h]
  rw [Finset.sum_map]
  rfl

def ext' {r : ℕ} (g : Fin r → ℕ) (i : ℕ) : ℕ := if h : i < r then g ⟨i, h⟩ else 0

def pos {r : ℕ} (g : Fin r → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (ext' g i + 1)

lemma pos_zero {r : ℕ} (g : Fin r → ℕ) : pos g 0 = 0 := by simp [pos]

lemma pos_succ {r : ℕ} (g : Fin r → ℕ) (j : ℕ) : pos g (j + 1) = pos g j + ext' g j + 1 := by
  unfold pos
  rw [Finset.sum_range_succ]
  ring

lemma pos_r {r : ℕ} (g : Fin r → ℕ) : pos g r = (∑ i, g i) + r := by
  unfold pos
  rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun i => ext' g i) r]
  simp [ext']

lemma pos_mono {r : ℕ} (g : Fin r → ℕ) {j j' : ℕ} (hj : j ≤ j') : pos g j ≤ pos g j' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hj)

lemma pos_strict {r : ℕ} (g : Fin r → ℕ) {j j' : ℕ} (hj : j < j') : pos g j < pos g j' := by
  have := pos_mono g (Nat.succ_le_of_lt hj)
  rw [pos_succ] at this
  omega

def Eg (m : ℕ) {r : ℕ} (g : Fin r → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => ∃ j : Fin r, x.val = pos g j.val)

lemma Eg_props {m r : ℕ} (g : Fin r → ℕ) (hsum : ∑ i, g i = m - r) (hr : r ≤ m) :
    ∃ hc : (Eg m g).card = r, ∀ j, ((Eg m g).orderEmbOfFin hc j).val = pos g j.val := by
  have hpr : pos g r = m := by rw [pos_r, hsum]; omega
  have hlt : ∀ j : Fin r, pos g j.val < m := fun j => hpr ▸ pos_strict g j.isLt
  let F : Fin r → Fin m := fun j => ⟨pos g j.val, hlt j⟩
  have hF : StrictMono F := fun a b hab => by
    show pos g a.val < pos g b.val
    exact pos_strict g hab
  have hE : Eg m g = Finset.univ.map ⟨F, hF.injective⟩ := by
    ext x
    simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj.symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  have hc : (Eg m g).card = r := by
    rw [hE, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨hc, fun j => ?_⟩
  have := Finset.orderEmbOfFin_unique hc (f := F)
    (fun j => by rw [hE]; exact Finset.mem_map_of_mem _ (Finset.mem_univ j)) hF
  rw [← this]

lemma gsz_Eg {m r : ℕ} (g : Fin r → ℕ) (hsum : ∑ i, g i = m - r) (hr : r ≤ m)
    (hc : (Eg m g).card = r) (j : Fin r) :
    gsz (Eg m g) ((Eg m g).orderEmbOfFin hc j) = g j := by
  obtain ⟨hc', hv⟩ := Eg_props g hsum hr
  have hpr : pos g r = m := by rw [pos_r, hsum]; omega
  rw [gsz_oe, hv]
  have hn : nxt (Eg m g) hc j = pos g (j.val + 1) := by
    unfold nxt
    split_ifs with hj
    · exact hv ⟨j.val + 1, hj⟩
    · have : j.val + 1 = r := by have := j.isLt; omega
      rw [this, hpr]
  rw [hn, pos_succ]
  have : ext' g j.val = g j := by simp [ext']
  omega

noncomputable def gE {m : ℕ} (r : ℕ) (E : Finset (Fin m)) (j : Fin r) : ℕ :=
  if h : E.card = r then gsz E (E.orderEmbOfFin h j) else 0

lemma gE_eq {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (j : Fin r) :
    gE r E j = gsz E (E.orderEmbOfFin h j) := by
  unfold gE; rw [dif_pos h]

lemma pos_gE {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (hm : 0 < m)
    (hE0 : (⟨0, hm⟩ : Fin m) ∈ E) :
    ∀ j (hj : j < r), pos (gE r E) j = (E.orderEmbOfFin h ⟨j, hj⟩).val := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [pos_zero]
    obtain ⟨i, hi⟩ := (mem_iff_oe h).1 hE0
    have : (⟨0, hj⟩ : Fin r) ≤ i := by rw [Fin.le_def]; exact Nat.zero_le _
    have h2 := Fin.le_def.1 ((E.orderEmbOfFin h).le_iff_le.2 this)
    rw [hi] at h2
    simp at h2
    omega
  | succ j ih =>
    intro hj
    have hj' : j < r := by omega
    rw [pos_succ, ih hj']
    have he : ext' (gE r E) j = gE r E ⟨j, hj'⟩ := by simp [ext', hj']
    rw [he, gE_eq h, gsz_oe]
    have h1 := oe_lt_nxt E h ⟨j, hj'⟩
    have hn : nxt E h ⟨j, hj'⟩ = (E.orderEmbOfFin h ⟨j + 1, hj⟩).val := by
      unfold nxt; rw [dif_pos hj]
    omega

lemma Eg_gE {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (hm : 0 < m)
    (hE0 : (⟨0, hm⟩ : Fin m) ∈ E) : Eg m (gE r E) = E := by
  ext x
  simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_iff_oe h]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, Fin.ext ?_⟩
    rw [hj, pos_gE h hm hE0 j.val j.isLt]
  · rintro ⟨j, rfl⟩
    exact ⟨j, (pos_gE h hm hE0 j.val j.isLt).symm⟩

lemma sum_gE {m r : ℕ} {E : Finset (Fin m)} (h : E.card = r) (hm : 0 < m)
    (hE0 : (⟨0, hm⟩ : Fin m) ∈ E) : ∑ j, gE r E j = m - r := by
  have h0 : ∀ x : Fin m, (⟨0, hm⟩ : Fin m) ≤ x := fun x => by rw [Fin.le_def]; exact Nat.zero_le _
  have := sum_gsz hE0 h0
  rw [sum_oe h _ (fun y hy => gsz_of_not_mem hy), Fintype.card_fin, h] at this
  rw [← this]
  exact Finset.sum_congr rfl (fun j _ => gE_eq h j)

end Gaps

section Parity

lemma inv_card_even {α : Type*} [LinearOrder α] [Fintype α] {p : Equiv.Perm α} (hp : Inv p) :
    Even (Fintype.card α) := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun i => i < p i)
  have h2 : (Finset.univ.filter (fun i => ¬ i < p i)) = Finset.univ.filter (fun i => p i < i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hp i).2, fun h => le_of_lt h⟩
  have h3 : (Finset.univ.filter (fun i => i < p i)).card =
      (Finset.univ.filter (fun i => p i < i)).card := by
    apply Finset.card_nbij' p p
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hp a).1]; exact ha.2
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hp a).1]; exact ha.2
    · intro a _; exact (hp a).1
    · intro a _; exact (hp a).1
  rw [h2, ← h3, Finset.card_univ] at h1
  exact ⟨_, h1.symm⟩

lemma cntN_odd {m : ℕ} (hm : ¬ Even m) : cntN m = 0 := by
  unfold cntN
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨p, hp⟩
  have := inv_card_even hp.1
  rw [Fintype.card_fin] at this
  exact hm this

lemma connN_odd {m : ℕ} (hm : ¬ Even m) : connN m = 0 := by
  unfold connN
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨p, hp⟩
  have := inv_card_even hp.1.1
  rw [Fintype.card_fin] at this
  exact hm this

lemma connN_zero : connN 0 = 0 := by
  unfold connN
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨p, hp⟩
  obtain ⟨⟨i, _⟩⟩ := hp.2.nonempty
  exact i.elim0

lemma cntN_zero : cntN 0 = 1 := by
  unfold cntN
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Equiv.ext fun i => i.elim0)⟩, ⟨⟨1, ?_⟩⟩⟩
  unfold Good Inv
  exact ⟨fun i => i.elim0, fun _ => true, fun i => i.elim0⟩

end Parity

section Final

lemma sum_comp (m r : ℕ) (hm : 0 < m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∑ E ∈ (Finset.univ.filter (fun E : Finset (Fin m) => (⟨0, hm⟩ : Fin m) ∈ E)).filter
        (fun E => E.card = r), ∏ y, cntN (gsz E y) =
      ∑ g ∈ Finset.Nat.antidiagonalTuple r (m - r), ∏ j, cntN (g j) := by
  apply Finset.sum_nbij' (gE r) (Eg m)
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact sum_gE hE.2 hm hE.1
  · intro g hg
    rw [Finset.Nat.mem_antidiagonalTuple] at hg
    obtain ⟨hc, _⟩ := Eg_props g hg hrm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hc⟩
    simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨0, by omega⟩, (pos_zero g).symm⟩
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    exact Eg_gE hE.2 hm hE.1
  · intro g hg
    rw [Finset.Nat.mem_antidiagonalTuple] at hg
    obtain ⟨hc, _⟩ := Eg_props g hg hrm
    funext j
    rw [gE_eq hc, gsz_Eg g hg hrm hc j]
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    rw [prod_oe hE.2 _ (fun y hy => by rw [gsz_of_not_mem hy, cntN_zero])]
    exact Finset.prod_congr rfl (fun j _ => by rw [gE_eq hE.2])

lemma sum_even (n k : ℕ) (hk : k ≤ n) :
    ∑ t : Fin (2 * k) → Fin (n + 1),
        (if (∑ i, (t i).val) = n - k then ∏ i, cntN (2 * (t i).val) else 0) =
      ∑ g ∈ Finset.Nat.antidiagonalTuple (2 * k) (2 * n - 2 * k), ∏ j, cntN (g j) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij_ne_zero (fun t _ _ => fun j => 2 * (t j).val)
  · intro t ht _
    rw [Finset.mem_filter] at ht
    rw [Finset.Nat.mem_antidiagonalTuple]
    show (∑ i, 2 * (t i).val) = 2 * n - 2 * k
    rw [← Finset.mul_sum, ht.2]
    omega
  · intro t1 _ _ t2 _ _ heq
    funext j
    have : 2 * (t1 j).val = 2 * (t2 j).val := congrFun heq j
    exact Fin.ext (by omega)
  · intro g hg hne
    rw [Finset.Nat.mem_antidiagonalTuple] at hg
    have hev : ∀ j, Even (g j) := by
      intro j
      by_contra hodd
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (cntN_odd hodd))
    have hle : ∀ j, g j ≤ 2 * n - 2 * k := fun j =>
      hg ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (Finset.mem_univ j)
    have h2 : ∀ j, 2 * (g j / 2) = g j := fun j => by
      obtain ⟨c, hc⟩ := hev j
      omega
    refine ⟨fun j => ⟨g j / 2, by have := hle j; omega⟩, ?_, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show (∑ i, g i / 2) = n - k
      have : ∑ i, g i = 2 * ∑ i, (g i / 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => (h2 i).symm)
      omega
    · show ∏ i, cntN (2 * (g i / 2)) ≠ 0
      have : ∏ i, cntN (2 * (g i / 2)) = ∏ i, cntN (g i) :=
        Finset.prod_congr rfl (fun i _ => by rw [h2 i])
      rw [this]
      exact hne
    · funext j
      exact h2 j
  · intro t _ _
    rfl

noncomputable def Gr (n r : ℕ) : ℕ :=
  connN r * ∑ g ∈ Finset.Nat.antidiagonalTuple r (2 * n - r), ∏ j, cntN (g j)

noncomputable def Fk (n k : ℕ) : ℕ :=
  if k = 0 then 0 else connectedCount k *
    ∑ t : Fin (2 * k) → Fin (n + 1),
      (if (∑ i, (t i).val) = n - k then ∏ i, count (t i).val else 0)

lemma count_eq (n : ℕ) : count n = cntN (2 * n) := rfl

lemma conn_eq (n : ℕ) : connectedCount n = connN (2 * n) := rfl

lemma term (n k : ℕ) (hk : k ≤ n) : Gr n (2 * k) = Fk n k := by
  unfold Gr Fk
  by_cases h0 : k = 0
  · subst h0
    simp [connN_zero]
  · rw [if_neg h0, conn_eq]
    congr 1
    simp only [count_eq]
    exact (sum_even n k hk).symm

lemma rec_main (n : ℕ) (hn : 0 < n) :
    count n = ∑ k : Fin (n + 1),
        (if k.val = 0 then 0 else connectedCount k.val *
          ∑ t : Fin (2 * k.val) → Fin (n + 1),
            (if (∑ i, (t i).val) = n - k.val then ∏ i, count (t i).val else 0)) := by
  have hm : 0 < 2 * n := by omega
  have ha0 : ∀ x : Fin (2 * n), (⟨0, hm⟩ : Fin (2 * n)) ≤ x := fun x => by
    rw [Fin.le_def]; exact Nat.zero_le _
  have hg := general ha0
  rw [Fintype.card_fin] at hg
  have hmaps : ∀ E ∈ Finset.univ.filter (fun E : Finset (Fin (2 * n)) => (⟨0, hm⟩ : Fin (2 * n)) ∈ E),
      E.card ∈ Finset.range (2 * n + 1) := fun E _ => by
    rw [Finset.mem_range]
    have := Finset.card_le_univ E
    rw [Fintype.card_fin] at this
    omega
  have step : ∀ r ∈ Finset.range (2 * n + 1),
      ∑ E ∈ (Finset.univ.filter (fun E : Finset (Fin (2 * n)) => (⟨0, hm⟩ : Fin (2 * n)) ∈ E)).filter
          (fun E => E.card = r), connN E.card * ∏ y, cntN (gsz E y) = Gr n r := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold Gr
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      rw [connN_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro E hE
      rw [Finset.mem_filter] at hE
      rw [hE.2, connN_zero, zero_mul]
    · rw [← sum_comp (2 * n) r hm h0 (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E hE
      rw [Finset.mem_filter] at hE
      rw [hE.2]
  have hbij : ∑ k ∈ Finset.range (n + 1), Gr n (2 * k) = ∑ r ∈ Finset.range (2 * n + 1), Gr n r := by
    apply Finset.sum_bij_ne_zero (fun k _ _ => 2 * k)
    · intro k hk _
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro a _ _ b _ _ h
      omega
    · intro r hr hne
      rw [Finset.mem_range] at hr
      have hev : Even r := by
        by_contra hodd
        exact hne (by unfold Gr; rw [connN_odd hodd, zero_mul])
      obtain ⟨c, hc⟩ := hev
      refine ⟨c, Finset.mem_range.2 (by omega), ?_, by omega⟩
      rw [show 2 * c = r by omega]
      exact hne
    · intro k _ _
      rfl
  have hfin := (Fin.sum_univ_eq_sum_range (Fk n) (n + 1)).symm
  calc count n = cntN (2 * n) := count_eq n
    _ = _ := hg
    _ = _ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ r ∈ Finset.range (2 * n + 1), Gr n r := Finset.sum_congr rfl step
    _ = ∑ k ∈ Finset.range (n + 1), Gr n (2 * k) := hbij.symm
    _ = ∑ k ∈ Finset.range (n + 1), Fk n k := Finset.sum_congr rfl (fun k hk =>
          term n k (by rw [Finset.mem_range] at hk; omega))
    _ = _ := hfin

end Final

section Small

instance decIsMatching (n : ℕ) : DecidablePred (IsMatching (n := n)) := fun p => by
  unfold IsMatching Cross; infer_instance

set_option maxRecDepth 100000 in
lemma count3 : count 3 = 14 := by
  rw [count, Nat.card_eq_fintype_card]
  decide

set_option maxRecDepth 100000 in
lemma count2 : count 2 = 3 := by
  rw [count, Nat.card_eq_fintype_card]
  decide

lemma count1 : count 1 = 1 := by
  rw [count, Nat.card_eq_fintype_card]
  decide

lemma count0 : count 0 = 1 := by
  rw [count, Nat.card_eq_fintype_card]
  decide

end Small

end A256330P

theorem OMA.solution : type_of% @OMA.S_oeis_a256330.main :=
  ⟨A256330P.count0, A256330P.count1, A256330P.count2, A256330P.count3, A256330P.rec_main⟩
