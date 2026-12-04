import OMAStatements.S_oeis_a327330

namespace OMA.Counter
open S_oeis_a327330

def tipA (v : Bool) (p : Point) : Point := if v then p + (0,-1) else p + (1,0)
def tipB (v : Bool) (p : Point) : Point := if v then p + (-1,1) else p + (-1,0)

theorem mem_ends {p : Piece} {x : Point} : x ∈ ends p ↔ tipA p.1 p.2 = x ∨ tipB p.1 p.2 = x := by
  rcases p with ⟨v,p⟩
  cases v <;> simp [ends, tipA, tipB, eq_comm]

theorem tips_ne (v : Bool) (p : Point) : tipA v p ≠ tipB v p := by
  cases v <;> simp [tipA, tipB, Prod.ext_iff]

theorem injA (v : Bool) : Function.Injective (tipA v) := by
  cases v <;> intro p q h <;> simpa [tipA] using h

theorem injB (v : Bool) : Function.Injective (tipB v) := by
  cases v <;> intro p q h <;> simpa [tipB] using h

def centers (s : Finset Piece) : Finset Point := s.image Prod.snd
def occupied (s : Finset Piece) : Finset Point := centers s ∪ s.biUnion ends
def freshEnds (s : Finset Piece) : Finset Point :=
  letI : DecidablePred (freeEnd s) := fun x => by unfold freeEnd; infer_instance
  (s.biUnion ends).filter (freeEnd s)
def added (v : Bool) (f : Finset Point) : Finset Piece := f.image fun x => (v,x)

theorem mem_occ {s : Finset Piece} {x : Point} : x ∈ occupied s ↔
    (∃ p ∈ s, p.2 = x) ∨ (∃ p ∈ s, x ∈ ends p) := by
  simp [occupied, centers]

theorem free_iff {s : Finset Piece} {x : Point} : freeEnd s x ↔
    (∃ p, (p ∈ s ∧ x ∈ ends p) ∧ ∀ q, (q ∈ s ∧ x ∈ ends q) → q = p) ∧
    ¬ (∃ p ∈ s, p.2 = x) := by
  simp only [freeEnd, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter,
    not_exists, not_and]
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨⟨p,hp⟩, hn⟩
    have hh (q : Piece) : (q ∈ s ∧ x ∈ ends q) ↔ q = p := by
      simpa only [Finset.mem_filter, Finset.mem_singleton] using (Finset.ext_iff.mp hp q)
    exact ⟨⟨p,(hh p).2 rfl,fun q => (hh q).1⟩,hn⟩
  · rintro ⟨⟨p,hp,hu⟩,hn⟩
    refine ⟨⟨p,Finset.ext fun q => ?_⟩,hn⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨hu q, fun h => h.symm ▸ hp⟩

theorem mem_fresh {s : Finset Piece} {x : Point} : x ∈ freshEnds s ↔ freeEnd s x := by
  simp only [freshEnds, Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨And.right, fun h => ⟨by obtain ⟨⟨p, hp, _⟩, _⟩ := free_iff.mp h; exact ⟨p,hp⟩,h⟩⟩

theorem mem_added {v : Bool} {f : Finset Point} {p : Piece} :
    p ∈ added v f ↔ p.1 = v ∧ p.2 ∈ f := by
  simp only [added, Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨rfl,hx⟩
  · rintro ⟨hv,hp⟩
    exact ⟨p.2,hp,Prod.ext hv.symm rfl⟩

theorem mem_cent_add {s : Finset Piece} {f : Finset Point} {v : Bool} {x : Point} :
    x ∈ centers (s ∪ added v f) ↔ x ∈ centers s ∨ x ∈ f := by
  simp only [centers, Finset.mem_image, Finset.mem_union, mem_added]
  constructor
  · rintro ⟨p, (hs | ha), rfl⟩
    · exact Or.inl ⟨p,hs,rfl⟩
    · exact Or.inr ha.2
  · rintro (⟨p,hp,rfl⟩ | hf)
    · exact ⟨p,Or.inl hp,rfl⟩
    · exact ⟨(v,x),Or.inr ⟨rfl,hf⟩,rfl⟩

theorem mem_tip_add {f : Finset Point} {v : Bool} {x : Point} :
    (∃ p ∈ added v f, x ∈ ends p) ↔
    x ∈ f.image (tipA v) ∨ x ∈ f.image (tipB v) := by
  simp only [mem_added, mem_ends, Finset.mem_image]
  constructor
  · rintro ⟨⟨b,p⟩, ⟨rfl,hp⟩, (h | h)⟩
    · exact Or.inl ⟨p,hp,h⟩
    · exact Or.inr ⟨p,hp,h⟩
  · rintro (⟨p,hp,h⟩ | ⟨p,hp,h⟩)
    · exact ⟨(v,p),⟨rfl,hp⟩,Or.inl h⟩
    · exact ⟨(v,p),⟨rfl,hp⟩,Or.inr h⟩

theorem mem_occ_add {s : Finset Piece} {f : Finset Point} {v : Bool} {x : Point} :
    x ∈ occupied (s ∪ added v f) ↔ (x ∈ occupied s ∨ x ∈ f) ∨
      (x ∈ f.image (tipA v) ∨ x ∈ f.image (tipB v)) := by
  have h : (∃ p, (p ∈ s ∨ p ∈ added v f) ∧ x ∈ ends p) ↔ (∃ p ∈ s, x ∈ ends p) ∨ (∃ p ∈ added v f, x ∈ ends p) := by
    grind
  simp only [occupied, Finset.mem_union, mem_cent_add, Finset.mem_biUnion, h, mem_tip_add]
  grind

theorem unique_add {v : Bool} {f : Finset Point} {x : Point} :
    (∃ p, (p ∈ added v f ∧ x ∈ ends p) ∧ ∀ q, (q ∈ added v f ∧ x ∈ ends q) → q = p) ↔
    ((x ∈ f.image (tipA v) ∧ x ∉ f.image (tipB v)) ∨
     (x ∈ f.image (tipB v) ∧ x ∉ f.image (tipA v))) := by
  have hh (P Q : Prop) : (P ∧ ¬ Q ∨ Q ∧ ¬ P) ↔ (P ∨ Q) ∧ ¬ (P ∧ Q) := by tauto
  rw [hh]
  constructor
  · rintro ⟨p,hp,hu⟩
    refine ⟨mem_tip_add.mp ⟨p,hp⟩, ?_⟩
    simp only [Finset.mem_image]
    rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have hA := hu (v,a) ⟨mem_added.mpr ⟨rfl,ha⟩,mem_ends.mpr (Or.inl ea)⟩
    have hB := hu (v,b) ⟨mem_added.mpr ⟨rfl,hb⟩,mem_ends.mpr (Or.inr eb)⟩
    have h : a = b := congrArg Prod.snd (hA.trans hB.symm)
    subst b
    exact tips_ne v a (ea.trans eb.symm)
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h | h
    · rcases Finset.mem_image.mp h with ⟨a,ha,ea⟩
      refine ⟨(v,a),⟨mem_added.mpr ⟨rfl,ha⟩,mem_ends.mpr (Or.inl ea)⟩,?_⟩
      rintro ⟨k,b⟩ ⟨hb,he⟩
      obtain ⟨hk,hb'⟩ := mem_added.mp hb
      change k = v at hk
      subst k
      rcases mem_ends.mp he with he | he
      · exact congrArg (fun z => (v,z)) (injA v (he.trans ea.symm))
      · exact (h₂ ⟨h,Finset.mem_image.mpr ⟨b,hb',he⟩⟩).elim
    · rcases Finset.mem_image.mp h with ⟨a,ha,ea⟩
      refine ⟨(v,a),⟨mem_added.mpr ⟨rfl,ha⟩,mem_ends.mpr (Or.inr ea)⟩,?_⟩
      rintro ⟨k,b⟩ ⟨hb,he⟩
      obtain ⟨hk,hb'⟩ := mem_added.mp hb
      change k = v at hk
      subst k
      rcases mem_ends.mp he with he | he
      · exact (h₂ ⟨Finset.mem_image.mpr ⟨b,hb',he⟩,h⟩).elim
      · exact congrArg (fun z => (v,z)) (injB v (he.trans ea.symm))

theorem fresh_step {s : Finset Piece} {f : Finset Point} {v : Bool} {x : Point}
    (hf : ∀ z, freeEnd s z → z ∈ f) :
    x ∈ freshEnds (s ∪ added v f) ↔
    ((x ∈ f.image (tipA v) ∧ x ∉ f.image (tipB v)) ∨
     (x ∈ f.image (tipB v) ∧ x ∉ f.image (tipA v))) ∧
       ¬ (x ∈ occupied s ∨ x ∈ f) := by
  have hc : (∃ p ∈ s ∪ added v f, p.2 = x) ↔ (∃ p ∈ s, p.2 = x) ∨ x ∈ f := by
    simpa only [centers, Finset.mem_image] using (mem_cent_add (s := s) (f := f) (v := v) (x := x))
  rw [mem_fresh, free_iff, hc, ← unique_add, mem_occ]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨⟨p,hp,hu⟩,hn⟩
    have hold : ¬ (∃ p ∈ s, x ∈ ends p) := by
      rintro ⟨q,hq,he⟩
      apply hn ∘ Or.inr ∘ hf x ∘ free_iff.mpr
      refine ⟨⟨q,⟨hq,he⟩, fun r ⟨hr,her⟩ => ?_⟩, fun h => hn (Or.inl h)⟩
      exact (hu r ⟨Or.inl hr,her⟩).trans (hu q ⟨Or.inl hq,he⟩).symm
    have hpa : p ∈ added v f := hp.1.resolve_left (fun h => hold ⟨p,h,hp.2⟩)
    refine ⟨⟨p,⟨hpa,hp.2⟩,fun q h => hu q ⟨Or.inr h.1,h.2⟩⟩,?_⟩
    rintro ((h | h) | h)
    · exact hn (Or.inl h)
    · exact hold h
    · exact hn (Or.inr h)
  · rintro ⟨⟨p,hp,hu⟩,hn⟩
    refine ⟨⟨p,⟨Or.inr hp.1,hp.2⟩,?_⟩,?_⟩
    · rintro q ⟨hq,he⟩
      exact hu q ⟨hq.resolve_left (fun h => hn (Or.inl (Or.inr ⟨q,h,he⟩))),he⟩
    · rintro (h | h)
      · exact hn (Or.inl (Or.inl h))
      · exact hn (Or.inr h)

def frontier (v : Bool) : Nat → Finset Point
  | 0 => {(0,0)}
  | n+1 => freshEnds (configuration v (n+1))
def kind (v : Bool) (n : Nat) : Bool := if n % 2 = 0 then v else !v

theorem config_step (v : Bool) (n : Nat) : configuration v (n+1) =
    configuration v n ∪ added (kind v n) (frontier v n) := by
  cases n with
  | zero => simp [configuration, added, frontier, kind]
  | succ n =>
    have h : (n+2)%2=0 ↔ ¬ (n+1)%2=0 := by omega
    change advance (if (n+2)%2=0 then !v else v) (configuration v (n+1)) = _
    simp only [h, ite_not, kind, advance, frontier, freshEnds, added]

theorem covered (v : Bool) (n : Nat) (x : Point) (h : freeEnd (configuration v n) x) : x ∈ frontier v n := by
  cases n with
  | zero => simp [freeEnd, configuration] at h
  | succ n => exact mem_fresh.mpr h

theorem front_nocenter (v : Bool) (n : Nat) {x : Point} (h : x ∈ frontier v n) : x ∉ centers (configuration v n) := by
  cases n with
  | zero => simp [centers, configuration]
  | succ n => simpa only [centers, Finset.mem_image] using (free_iff.mp (mem_fresh.mp h)).2

theorem centers_inj (v : Bool) (n : Nat) : Set.InjOn Prod.snd (↑(configuration v n) : Set Piece) := by
  induction n with
  | zero => simp [configuration]
  | succ n ih =>
    intro p hp q hq he
    simp only [Finset.mem_coe, config_step v n, Finset.mem_union, mem_added] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact ih hp hq he
    · exfalso
      exact front_nocenter v n hq.2 (Finset.mem_image.mpr ⟨p,hp,he⟩)
    · exfalso
      exact front_nocenter v n hp.2 (Finset.mem_image.mpr ⟨q,hq,he.symm⟩)
    · exact Prod.ext (hp.1.trans hq.1.symm) he

def Box (n : Nat) (p : Point) : Prop := -(n : ℤ) ≤ p.1 ∧ p.1 ≤ n ∧ -(n : ℤ) ≤ p.2 ∧ p.2 ≤ n

theorem box_mono {n m : Nat} {p : Point} (h : n ≤ m) (hp : Box n p) : Box m p := by
  unfold Box at *
  omega

theorem tipA_box {n : Nat} {p : Point} (v : Bool) (h : Box n p) : Box (n+1) (tipA v p) := by
  unfold Box at *
  cases v <;> simp [tipA] <;> omega

theorem tipB_box {n : Nat} {p : Point} (v : Bool) (h : Box n p) : Box (n+1) (tipB v p) := by
  unfold Box at *
  cases v <;> simp [tipB] <;> omega

theorem box_image {n : Nat} {s : Finset Point} {f : Point → Point}
    (hs : ∀ p ∈ s, Box n p) (hf : ∀ p, Box n p → Box (n+1) (f p)) :
    ∀ p ∈ s.image f, Box (n+1) p := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  exact hf q (hs q hq)

theorem frontier_box (v : Bool) (n : Nat) (h : ∀ p ∈ occupied (configuration v n), Box n p) :
    ∀ p ∈ frontier v n, Box n p := by
  intro p hp
  cases n with
  | zero =>
    have he : p = (0,0) := Finset.mem_singleton.mp hp
    subst p
    simp [Box]
  | succ n =>
    obtain ⟨⟨q,hq,_⟩,_⟩ := free_iff.mp (mem_fresh.mp hp)
    exact h p (mem_occ.mpr (Or.inr ⟨q,hq⟩))

theorem occupied_box (v : Bool) (n : Nat) : ∀ p ∈ occupied (configuration v n), Box n p := by
  induction n with
  | zero => simp [configuration, occupied, centers]
  | succ n ih =>
    intro p hp
    rw [config_step v n, mem_occ_add] at hp
    have hf := frontier_box v n ih
    rcases hp with (h | h) | (h | h)
    · exact box_mono (Nat.le_succ n) (ih _ h)
    · exact box_mono (Nat.le_succ n) (hf _ h)
    · exact box_image hf (fun _ => tipA_box _) _ h
    · exact box_image hf (fun _ => tipB_box _) _ h

def idx (p : Point) : Nat := (p.1 + 128 + 260 * (p.2 + 128)).toNat

theorem idx_inj {p q : Point} (hp : Box 128 p) (hq : Box 128 q) (h : idx p = idx q) : p = q := by
  unfold idx at h
  unfold Box at hp hq
  apply Prod.ext <;> omega

theorem idx_lt {p : Point} (hp : Box 128 p) : idx p < 2^17 := by
  unfold idx Box at *
  omega

def Enc (t : Nat) (s : Finset Point) : Prop := ∀ i, t.testBit i = true ↔ ∃ p ∈ s, idx p = i

theorem enc_union {t u : Nat} {s f : Finset Point} (ht : Enc t s) (hu : Enc u f) : Enc (t ||| u) (s ∪ f) := by
  intro i
  simp only [Nat.testBit_or, Bool.or_eq_true, ht i, hu i, Finset.mem_union]
  grind

def minusBits (t u : Nat) : Nat := t ^^^ (t &&& u)

theorem bit_minus (t u i : Nat) : (minusBits t u).testBit i = (t.testBit i && !u.testBit i) := by
  simp only [minusBits, Nat.testBit_xor, Nat.testBit_and]
  cases t.testBit i <;> cases u.testBit i <;> rfl

theorem enc_minus {t u : Nat} {s f : Finset Point} (ht : Enc t s) (hu : Enc u f)
    (hs : ∀ p ∈ s, Box 128 p) (hf : ∀ p ∈ f, Box 128 p) : Enc (minusBits t u) (s \ f) := by
  intro i
  simp only [bit_minus, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ht i, hu i, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p,hp,hi⟩, hn⟩
    exact ⟨p,⟨hp, fun h => hn ⟨p,h,hi⟩⟩,hi⟩
  · rintro ⟨p,⟨hp,hn⟩,hi⟩
    refine ⟨⟨p,hp,hi⟩,?_⟩
    rintro ⟨q,hq,hqi⟩
    exact hn (idx_inj (hf q hq) (hs p hp) (hqi.trans hi.symm) ▸ hq)

theorem enc_left {t d : Nat} {s : Finset Point} {f : Point → Point} (ht : Enc t s)
    (hf : ∀ p ∈ s, idx (f p) = idx p + d) : Enc (t <<< d) (s.image f) := by
  intro i
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ht (i-d), Finset.mem_image]
  constructor
  · rintro ⟨hd,p,hp,hi⟩
    exact ⟨f p,⟨p,hp,rfl⟩,by rw [hf p hp,hi]; omega⟩
  · rintro ⟨q,⟨p,hp,rfl⟩,hi⟩
    rw [hf p hp] at hi
    exact ⟨by omega,p,hp,by omega⟩

theorem enc_right {t d : Nat} {s : Finset Point} {f : Point → Point} (ht : Enc t s)
    (hf : ∀ p ∈ s, idx (f p) + d = idx p) : Enc (t >>> d) (s.image f) := by
  intro i
  simp only [Nat.testBit_shiftRight, ht (d+i), Finset.mem_image]
  constructor
  · rintro ⟨p,hp,hi⟩
    exact ⟨f p,⟨p,hp,rfl⟩,by have := hf p hp; omega⟩
  · rintro ⟨q,⟨p,hp,rfl⟩,hi⟩
    exact ⟨p,hp,by have := hf p hp; omega⟩

def shiftA (v : Bool) (t : Nat) : Nat := if v then t >>> 260 else t <<< 1
def shiftB (v : Bool) (t : Nat) : Nat := if v then t <<< 259 else t >>> 1

theorem enc_A {t : Nat} {s : Finset Point} (v : Bool) (ht : Enc t s) (hs : ∀ p ∈ s, Box 127 p) :
    Enc (shiftA v t) (s.image (tipA v)) := by
  cases v
  · apply enc_left ht
    intro p hp
    have h := hs p hp
    unfold Box at h
    simp [idx, tipA]
    omega
  · apply enc_right ht
    intro p hp
    have h := hs p hp
    unfold Box at h
    simp [idx, tipA]
    omega

theorem enc_B {t : Nat} {s : Finset Point} (v : Bool) (ht : Enc t s) (hs : ∀ p ∈ s, Box 127 p) :
    Enc (shiftB v t) (s.image (tipB v)) := by
  cases v
  · apply enc_right ht
    intro p hp
    have h := hs p hp
    unfold Box at h
    simp [idx, tipB]
    omega
  · apply enc_left ht
    intro p hp
    have h := hs p hp
    unfold Box at h
    simp [idx, tipB]
    omega

def simBits : Nat → Bool → Nat × Nat × Nat
  | 0, _ => (0, 1 <<< 33408, 0)
  | n+1, v =>
    let st := simBits n v
    let a := shiftA (kind v n) st.2.1
    let b := shiftB (kind v n) st.2.1
    let old := st.1 ||| st.2.1
    (old ||| (a ||| b), minusBits (minusBits a b ||| minusBits b a) old, st.2.2 ||| st.2.1)

theorem enc_zero : Enc 0 ∅ := by simp [Enc]
theorem enc_start : Enc (1 <<< 33408) {(0,0)} := by
  intro i
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  simp [idx]

theorem box_union {s f : Finset Point} (hs : ∀ p ∈ s, Box 128 p) (hf : ∀ p ∈ f, Box 128 p) :
    ∀ p ∈ s ∪ f, Box 128 p := by
  intro p hp
  exact (Finset.mem_union.mp hp).elim (hs p) (hf p)

theorem box_minus {s f : Finset Point} (hs : ∀ p ∈ s, Box 128 p) :
    ∀ p ∈ s \ f, Box 128 p := fun p hp => hs p (Finset.mem_sdiff.mp hp).1

theorem sim_spec (v : Bool) (n : Nat) (hn : n ≤ 128) :
    Enc (simBits n v).1 (occupied (configuration v n)) ∧
    Enc (simBits n v).2.1 (frontier v n) ∧
    Enc (simBits n v).2.2 (centers (configuration v n)) := by
  induction n with
  | zero =>
    simpa only [simBits, configuration, occupied, centers, Finset.image_empty,
      Finset.biUnion_empty, Finset.empty_union, frontier] using And.intro enc_zero (And.intro enc_start enc_zero)
  | succ n ih =>
    obtain ⟨eo,ef,ec⟩ := ih (by omega)
    have ho := occupied_box v n
    have hf := frontier_box v n ho
    have ha := box_image hf (fun _ => tipA_box (kind v n))
    have hb := box_image hf (fun _ => tipB_box (kind v n))
    have h127 : n ≤ 127 := by omega
    have h128 : n ≤ 128 := by omega
    have ea := enc_A (kind v n) ef (fun p hp => box_mono h127 (hf p hp))
    have eb := enc_B (kind v n) ef (fun p hp => box_mono h127 (hf p hp))
    have eold := enc_union eo ef
    have hOld := box_union (fun p hp => box_mono h128 (ho p hp)) (fun p hp => box_mono h128 (hf p hp))
    have hA := fun p hp => box_mono hn (ha p hp)
    have hB := fun p hp => box_mono hn (hb p hp)
    have hdiff := enc_minus (enc_union (enc_minus ea eb hA hB) (enc_minus eb ea hB hA)) eold
      (box_union (box_minus hA) (box_minus hB)) hOld
    have eqO : occupied (configuration v (n+1)) =
        (occupied (configuration v n) ∪ frontier v n) ∪
          ((frontier v n).image (tipA (kind v n)) ∪ (frontier v n).image (tipB (kind v n))) := by
      apply Finset.ext
      intro p
      rw [config_step v n, mem_occ_add, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    have eqF : frontier v (n+1) =
        (((frontier v n).image (tipA (kind v n)) \ (frontier v n).image (tipB (kind v n))) ∪
         ((frontier v n).image (tipB (kind v n)) \ (frontier v n).image (tipA (kind v n)))) \
          (occupied (configuration v n) ∪ frontier v n) := by
      apply Finset.ext
      intro p
      change p ∈ freshEnds (configuration v (n+1)) ↔ _
      rw [config_step v n, fresh_step (covered v n)]
      simp only [Finset.mem_sdiff, Finset.mem_union]
    have eqC : centers (configuration v (n+1)) = centers (configuration v n) ∪ frontier v n := by
      apply Finset.ext
      intro p
      rw [config_step v n, mem_cent_add, Finset.mem_union]
    rw [eqO, eqF, eqC]
    exact ⟨enc_union eold (enc_union ea eb), hdiff, enc_union ec ef⟩

def pc : Nat → Nat → Nat
  | 0, n => n % 2
  | k+1, n => if n = 0 then 0 else pc k (n % (1 <<< (1 <<< k))) + pc k (n >>> (1 <<< k))

theorem pc_spec (k n : Nat) : pc k n = ∑ i ∈ Finset.range (1 <<< k), (n.testBit i).toNat := by
  induction k generalizing n with
  | zero =>
    simp only [pc, Nat.shiftLeft_zero, Finset.sum_range_one]
    rw [← Nat.decide_shiftRight_mod_two_eq_one, Nat.shiftRight_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ k ih =>
    rw [pc]
    split
    · subst n; simp
    · rw [ih, ih, Nat.shiftLeft_succ, two_mul, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hil := Finset.mem_range.mp hi
        have he : 1 <<< (1 <<< k) = 2 ^ (1 <<< k) := by rw [Nat.shiftLeft_eq, one_mul]
        simp [he, hil]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [Nat.testBit_shiftRight, Nat.add_comm]

theorem pc_enc {t : Nat} {s : Finset Point} (h : Enc t s) (hb : ∀ p ∈ s, Box 128 p) : pc 17 t = s.card := by
  have hsub : s.image idx ⊆ Finset.range (1 <<< 17) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (idx_lt (hb p hp))
  rw [pc_spec, ← Finset.card_image_of_injOn (s := s) (f := idx) (fun p hp q hq => idx_inj (hb p hp) (hb q hq))]
  have he (i : Nat) : t.testBit i = true ↔ i ∈ s.image idx := (h i).trans Finset.mem_image.symm
  calc
    _ = ∑ i ∈ Finset.range (1 <<< 17), (if i ∈ s.image idx then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hm : i ∈ s.image idx
      · simp [hm, (he i).mpr hm]
      · have hfalse : t.testBit i = false := Bool.eq_false_of_not_eq_true (fun h => hm ((he i).mp h))
        simp [hm,hfalse]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Finset.sum_const]; simp

theorem sim_card_at (v : Bool) (n : Nat) (hn : n ≤ 128) :
    pc 17 (simBits n v).2.2 = (configuration v n).card := by
  have hBound (p : Point) (hp : p ∈ centers (configuration v n)) : Box 128 p :=
    box_mono hn (occupied_box v n p (Finset.mem_union_left _ hp))
  exact (pc_enc (sim_spec v n hn).2.2 hBound).trans (Finset.card_image_of_injOn (centers_inj v n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_false : pc 17 (simBits 128 false).2.2 = 7273 := by cbv

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_true : pc 17 (simBits 128 true).2.2 = 7277 := by cbv

theorem count_false : (configuration false 128).card = 7273 :=
  (sim_card_at false 128 (Nat.le_refl 128)).symm.trans eval_false

theorem count_true : (configuration true 128).card = 7277 :=
  (sim_card_at true 128 (Nat.le_refl 128)).symm.trans eval_true

end OMA.Counter

open OMA.S_oeis_a327330 OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327330.main) := by
  intro h
  have he : (configuration false 128).card = (configuration true 128).card := h 7
  have hn : (7273 : Nat) ≠ 7277 := by decide
  exact hn (count_false.symm.trans (he.trans count_true))