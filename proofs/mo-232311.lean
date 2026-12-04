import OMAStatements.S_mo_232311
import Mathlib
namespace OMA.X_mo_232311
open OMA.S_mo_232311 Finset

def par {n : ℕ} (x : Vertex n) : ZMod 2 := ∑ i, if x i then 1 else 0
def flip {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n := Function.update x i (!x i)
def pointTerm {n : ℕ} (x : Vertex n) : Term n := fun i => some (x i)
def edgeTerm {n : ℕ} (x : Vertex n) (i : Fin n) : Term n := Function.update (pointTerm x) i none

theorem zmod2_add_one_ne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
theorem zmod2_ne_iff : ∀ a b : ZMod 2, a ≠ b ↔ a = b + 1 := by decide
theorem bool_val (b : Bool) : ((if !b then 1 else 0) : ZMod 2) = (if b then 1 else 0) + 1 := by
  cases b <;> decide

theorem par_flip {n : ℕ} (x : Vertex n) (i : Fin n) : par (flip x i) = par x + 1 := by
  unfold par flip
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun j => (if Function.update x i (!x i) j then 1 else 0 : ZMod 2)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun j => (if x j then 1 else 0 : ZMod 2)) (Finset.mem_univ i)
  rw [← h1, ← h2]
  have h3 : ∑ j ∈ Finset.univ.erase i, (if Function.update x i (!x i) j then 1 else 0 : ZMod 2) =
      ∑ j ∈ Finset.univ.erase i, (if x j then 1 else 0 : ZMod 2) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h3]
  simp only [Function.update_self, bool_val]
  ring

theorem flip_apply_self {n : ℕ} (x : Vertex n) (i : Fin n) : flip x i i = !x i := by
  simp [flip]
theorem flip_apply_ne {n : ℕ} (x : Vertex n) {i j : Fin n} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, Function.update_of_ne h]
theorem flip_flip {n : ℕ} (x : Vertex n) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip_apply_self]
  · rw [flip_apply_ne _ h, flip_apply_ne _ h]
theorem flip_ne {n : ℕ} (x : Vertex n) (i : Fin n) : flip x i ≠ x := by
  intro h; have := congrFun h i; rw [flip_apply_self] at this; cases hx : x i <;> simp_all
theorem flip_inj {n : ℕ} (x : Vertex n) {i j : Fin n} (h : flip x i = flip x j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne _ hij] at this
  cases hx : x i <;> simp_all

theorem mem_term {n : ℕ} (t : Term n) (x : Vertex n) :
    x ∈ t.denote ↔ ∀ i, t i = none ∨ t i = some (x i) := by
  simp [Term.denote]

theorem mem_dnf {n : ℕ} (d : DNF n) (x : Vertex n) :
    x ∈ d.denote ↔ ∃ t ∈ d, x ∈ t.denote := by
  simp [DNF.denote]

theorem mem_point {n : ℕ} (x y : Vertex n) : y ∈ (pointTerm x).denote ↔ y = x := by
  rw [mem_term]
  constructor
  · intro h; funext i; rcases h i with h | h <;> simp [pointTerm] at h; exact h.symm
  · rintro rfl i; right; rfl

theorem mem_edge {n : ℕ} (x : Vertex n) (i : Fin n) (y : Vertex n) :
    y ∈ (edgeTerm x i).denote ↔ y = x ∨ y = flip x i := by
  rw [mem_term]
  constructor
  · intro h
    by_cases hy : y i = x i
    · left; funext j
      by_cases hj : j = i
      · subst hj; exact hy
      · rcases h j with h | h <;> simp [edgeTerm, Function.update_of_ne hj, pointTerm] at h
        exact h.symm
    · right; funext j
      by_cases hj : j = i
      · subst hj; rw [flip_apply_self]; cases hx : x j <;> cases hyj : y j <;> simp_all
      · rw [flip_apply_ne _ hj]
        rcases h j with h | h <;> simp [edgeTerm, Function.update_of_ne hj, pointTerm] at h
        exact h.symm
  · rintro (rfl | rfl) j
    · by_cases hj : j = i
      · subst hj; left; simp [edgeTerm]
      · right; simp [edgeTerm, Function.update_of_ne hj, pointTerm]
    · by_cases hj : j = i
      · subst hj; left; simp [edgeTerm]
      · right; simp [edgeTerm, Function.update_of_ne hj, pointTerm, flip_apply_ne _ hj]

theorem lit_point {n : ℕ} (x : Vertex n) : (pointTerm x).literals = n := by
  simp [Term.literals, pointTerm]

theorem edgeTerm_self {n : ℕ} (x : Vertex n) (i : Fin n) : edgeTerm x i i = none := by
  simp [edgeTerm]
theorem edgeTerm_ne {n : ℕ} (x : Vertex n) {i j : Fin n} (h : j ≠ i) :
    edgeTerm x i j = some (x j) := by
  simp [edgeTerm, Function.update_of_ne h, pointTerm]

theorem lit_edge {n : ℕ} (x : Vertex n) (i : Fin n) : (edgeTerm x i).literals = n - 1 := by
  unfold Term.literals
  have : (Finset.univ.filter fun j => edgeTerm x i j ≠ none) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    by_cases hj : j = i
    · subst hj; simp [edgeTerm_self]
    · simp [edgeTerm_ne x hj, hj]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]


theorem bool_cases (a b : Bool) : a = b ∨ a = !b := by cases a <;> cases b <;> simp

theorem par_cons {n : ℕ} (b : Bool) (y : Vertex n) :
    par (Fin.cons b y : Vertex (n + 1)) = (if b then 1 else 0) + par y := by
  unfold par
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem par_eq_cons {n : ℕ} (z : Vertex (n + 1)) :
    par z = (if z 0 then 1 else 0) + par (Fin.tail z) := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  exact par_cons _ _

theorem mem_cons_term {n : ℕ} (b : Option Bool) (t : Term n) (z : Vertex (n + 1)) :
    z ∈ Term.denote (Fin.cons b t : Term (n + 1)) ↔
      (b = none ∨ b = some (z 0)) ∧ Fin.tail z ∈ t.denote := by
  rw [mem_term, mem_term, Fin.forall_fin_succ]
  simp [Fin.tail]

def liftD {n : ℕ} (b : Bool) (d : DNF n) : DNF (n + 1) :=
  d.image (fun t => (Fin.cons (some b) t : Term (n + 1)))

theorem mem_liftD {n : ℕ} (b : Bool) (d : DNF n) (z : Vertex (n + 1)) :
    z ∈ (liftD b d).denote ↔ z 0 = b ∧ Fin.tail z ∈ d.denote := by
  rw [mem_dnf, mem_dnf]
  simp only [liftD, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
    rw [mem_cons_term] at hz
    refine ⟨?_, t, ht, hz.2⟩
    rcases hz.1 with h | h
    · simp at h
    · exact (Option.some_injective _ h).symm
  · rintro ⟨h0, t, ht, hz⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (mem_cons_term _ _ _).2 ⟨Or.inr (by rw [h0]), hz⟩⟩

theorem card_liftD {n : ℕ} (b : Bool) (d : DNF n) : (liftD b d).card ≤ d.card :=
  Finset.card_image_le

def sres {n : ℕ} (s : Finset (Vertex (n + 1))) (b : Bool) : Finset (Vertex n) :=
  Finset.univ.filter (fun y => (Fin.cons b y : Vertex (n + 1)) ∈ s)

theorem mem_sres {n : ℕ} (s : Finset (Vertex (n + 1))) (b : Bool) (y : Vertex n) :
    y ∈ sres s b ↔ (Fin.cons b y : Vertex (n + 1)) ∈ s := by
  simp [sres]

theorem mem_iff_sres {n : ℕ} (s : Finset (Vertex (n + 1))) (z : Vertex (n + 1)) :
    z ∈ s ↔ Fin.tail z ∈ sres s (z 0) := by
  rw [mem_sres, Fin.cons_self_tail]

theorem card_vertex (n : ℕ) : (Finset.univ : Finset (Vertex n)).card = 2 ^ n := by
  simp

/-- One term per column above a point of the last `n` coordinates. -/
def colTerm {n : ℕ} (s : Finset (Vertex (n + 1))) (y : Vertex n) : Term (n + 1) :=
  Fin.cons (if (Fin.cons false y : Vertex (n + 1)) ∈ s ∧ (Fin.cons true y : Vertex (n + 1)) ∈ s
    then none else if (Fin.cons false y : Vertex (n + 1)) ∈ s then some false else some true)
    (pointTerm y)

theorem mem_colTerm {n : ℕ} (s : Finset (Vertex (n + 1))) (y : Vertex n)
    (hy : (Fin.cons false y : Vertex (n + 1)) ∈ s ∨ (Fin.cons true y : Vertex (n + 1)) ∈ s)
    (z : Vertex (n + 1)) : z ∈ (colTerm s y).denote ↔ Fin.tail z = y ∧ z ∈ s := by
  unfold colTerm
  rw [mem_cons_term, mem_point]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← Fin.cons_self_tail z, h2]
    split_ifs at h1 with hA hB
    · cases hz : z 0 <;> simp [hA.1, hA.2]
    · rcases h1 with h1 | h1
      · simp at h1
      · rw [← (Option.some_injective _ h1)]; exact hB
    · rcases h1 with h1 | h1
      · simp at h1
      · rw [← (Option.some_injective _ h1)]
        rcases hy with hy | hy
        · exact absurd hy hB
        · exact hy
  · rintro ⟨h2, hz⟩
    refine ⟨?_, h2⟩
    have hz' : (Fin.cons (z 0) y : Vertex (n + 1)) ∈ s := by rw [← h2, Fin.cons_self_tail]; exact hz
    split_ifs with hA hB
    · left; rfl
    · right; cases hz0 : z 0
      · rfl
      · rw [hz0] at hz'; exact absurd ⟨hB, hz'⟩ hA
    · right; cases hz0 : z 0
      · rw [hz0] at hz'; exact absurd hz' hB
      · rfl

theorem bound_G (n : ℕ) (s : Finset (Vertex (n + 1))) :
    ∃ d : DNF (n + 1), d.denote = s ∧ d.card ≤ 2 ^ n := by
  classical
  let F := Finset.univ.filter (fun y : Vertex n =>
    (Fin.cons false y : Vertex (n + 1)) ∈ s ∨ (Fin.cons true y : Vertex (n + 1)) ∈ s)
  refine ⟨F.image (colTerm s), ?_, ?_⟩
  · ext z
    rw [mem_dnf]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩
      exact ((mem_colTerm s y (Finset.mem_filter.1 hy).2 z).1 hz).2
    · intro hz
      have hy : Fin.tail z ∈ F := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [mem_iff_sres, mem_sres] at hz
        cases h : z 0 <;> rw [h] at hz
        · exact Or.inl hz
        · exact Or.inr hz
      exact ⟨_, ⟨_, hy, rfl⟩, (mem_colTerm s _ (Finset.mem_filter.1 hy).2 z).2 ⟨rfl, hz⟩⟩
  · calc (F.image (colTerm s)).card ≤ F.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Vertex n)).card := Finset.card_le_univ _
      _ = 2 ^ n := card_vertex n


theorem bval_ne (a b : Bool) (h : a ≠ b) :
    ((if a then 1 else 0 : ZMod 2)) = (if b then 1 else 0) + 1 := by
  cases a <;> cases b <;> simp_all <;> decide

theorem mem_dnf_union {n : ℕ} (d d' : DNF n) (z : Vertex n) :
    z ∈ (d ∪ d').denote ↔ z ∈ d.denote ∨ z ∈ d'.denote := by
  rw [mem_dnf, mem_dnf, mem_dnf]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hz⟩
    · exact Or.inl ⟨t, ht, hz⟩
    · exact Or.inr ⟨t, ht, hz⟩
  · rintro (⟨t, ht, hz⟩ | ⟨t, ht, hz⟩)
    · exact ⟨t, Or.inl ht, hz⟩
    · exact ⟨t, Or.inr ht, hz⟩

theorem mem_dnf_single {n : ℕ} (t : Term n) (z : Vertex n) :
    z ∈ DNF.denote ({t} : DNF n) ↔ z ∈ t.denote := by
  rw [mem_dnf]; simp

theorem mem_dnf_empty {n : ℕ} (z : Vertex n) : z ∉ DNF.denote (∅ : DNF n) := by
  rw [mem_dnf]; simp

theorem bound_L : ∀ (n : ℕ) (s : Finset (Vertex (n + 1))) (e o : Vertex (n + 1)),
    e ∉ s → o ∉ s → par e ≠ par o → ∃ d : DNF (n + 1), d.denote = s ∧ d.card + 1 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro s e o he ho hp
    refine ⟨∅, ?_, by simp⟩
    have h0 : e 0 ≠ o 0 := by
      intro h; apply hp
      rw [par_eq_cons e, par_eq_cons o, h, Subsingleton.elim (Fin.tail e) (Fin.tail o)]
    ext z
    simp only [mem_dnf_empty, false_iff]
    intro hz
    rcases bool_cases (z 0) (e 0) with h | h
    · have : z = e := by funext i; fin_cases i; exact h
      exact he (this ▸ hz)
    · have : z = o := by
        funext i; fin_cases i
        show z 0 = o 0
        rw [h]; cases he0 : e 0 <;> cases ho0 : o 0 <;> simp_all
      exact ho (this ▸ hz)
  | succ n ih =>
    classical
    intro s e o he ho hp
    rw [par_eq_cons e, par_eq_cons o] at hp
    by_cases h0 : e 0 = o 0
    · -- same half
      rw [h0] at hp
      have hp' : par (Fin.tail e) ≠ par (Fin.tail o) := fun h => hp (by rw [h])
      obtain ⟨d0, hd0, hc0⟩ := ih (sres s (e 0)) (Fin.tail e) (Fin.tail o)
        (by rw [← mem_iff_sres]; exact he) (by rw [h0, ← mem_iff_sres]; exact ho) hp'
      obtain ⟨d1, hd1, hc1⟩ := bound_G n (sres s (!e 0))
      refine ⟨liftD (e 0) d0 ∪ liftD (!e 0) d1, ?_, ?_⟩
      · ext z
        rw [mem_dnf_union, mem_liftD, mem_liftD, hd0, hd1, mem_iff_sres s z]
        rcases bool_cases (z 0) (e 0) with h | h <;> rw [h] <;> simp
      · have := Finset.card_union_le (liftD (e 0) d0) (liftD (!e 0) d1)
        have := card_liftD (e 0) d0
        have := card_liftD (!e 0) d1
        rw [pow_succ]; omega
    · -- different halves
      have ho0 : o 0 = !e 0 := by cases a : e 0 <;> cases b : o 0 <;> simp_all
      have hpe : par (Fin.tail e) = par (Fin.tail o) := by
        by_contra hc
        have h1 := (zmod2_ne_iff _ _).1 hc
        apply hp
        rw [h1, bval_ne (o 0) (e 0) (Ne.symm h0)]
        ring
      set x' : Vertex (n + 1) := flip (Fin.tail e) 0 with hx'
      have hpx : par x' = par (Fin.tail e) + 1 := par_flip _ _
      obtain ⟨d0, hd0, hc0⟩ := ih ((sres s (e 0)).erase x') (Fin.tail e) x'
        (by rw [Finset.mem_erase, ← mem_iff_sres]; exact fun h => he h.2)
        (Finset.notMem_erase _ _)
        (by rw [hpx]; exact fun h => zmod2_add_one_ne _ h.symm)
      obtain ⟨d1, hd1, hc1⟩ := ih ((sres s (o 0)).erase x') (Fin.tail o) x'
        (by rw [Finset.mem_erase, ← mem_iff_sres]; exact fun h => ho h.2)
        (Finset.notMem_erase _ _)
        (by rw [hpx, hpe]; exact fun h => zmod2_add_one_ne _ h.symm)
      let C : DNF (n + 1 + 1) :=
        if (Fin.cons false x' : Vertex (n + 1 + 1)) ∈ s ∨ (Fin.cons true x' : Vertex (n + 1 + 1)) ∈ s
        then {colTerm s x'} else ∅
      have hC : C.card ≤ 1 := by
        simp only [C]; split_ifs <;> simp
      have hCmem : ∀ z, z ∈ C.denote ↔ Fin.tail z = x' ∧ z ∈ s := by
        intro z
        simp only [C]
        split_ifs with hc
        · rw [mem_dnf_single, mem_colTerm s x' hc]
        · simp only [mem_dnf_empty, false_iff]
          rintro ⟨h1, h2⟩
          rw [← Fin.cons_self_tail z, h1] at h2
          cases hz : z 0 <;> rw [hz] at h2
          · exact hc (Or.inl h2)
          · exact hc (Or.inr h2)
      refine ⟨liftD (e 0) d0 ∪ liftD (o 0) d1 ∪ C, ?_, ?_⟩
      · ext z
        rw [mem_dnf_union, mem_dnf_union, mem_liftD, mem_liftD, hd0, hd1, hCmem,
          Finset.mem_erase, Finset.mem_erase, mem_iff_sres s z]
        rcases bool_cases (z 0) (e 0) with h | h
        · rw [h]
          by_cases ht : Fin.tail z = x' <;> simp [ht, h0]
        · rw [h, ← ho0]
          have hne : o 0 ≠ e 0 := Ne.symm h0
          by_cases ht : Fin.tail z = x' <;> simp [ht, hne]
      · have := Finset.card_union_le (liftD (e 0) d0 ∪ liftD (o 0) d1) C
        have := Finset.card_union_le (liftD (e 0) d0) (liftD (o 0) d1)
        have := card_liftD (e 0) d0
        have := card_liftD (o 0) d1
        rw [pow_succ]; omega


theorem zmod2_add_one_add_one : ∀ b : ZMod 2, b + 1 + 1 = b := by decide

def Qc {n : ℕ} (ε : ZMod 2) : Finset (Vertex n) := Finset.univ.filter (fun x => par x = ε)

theorem mem_Qc {n : ℕ} (ε : ZMod 2) (x : Vertex n) : x ∈ Qc ε ↔ par x = ε := by simp [Qc]

theorem card_Qc_eq {n : ℕ} (i0 : Fin n) (ε : ZMod 2) :
    (Qc (n := n) ε).card = (Qc (n := n) (ε + 1)).card := by
  refine Finset.card_bij (fun x _ => flip x i0) ?_ ?_ ?_
  · intro x hx; rw [mem_Qc] at hx ⊢; rw [par_flip, hx]
  · intro x _ y _ h; rw [← flip_flip x i0, h, flip_flip]
  · intro y hy
    refine ⟨flip y i0, ?_, flip_flip y i0⟩
    rw [mem_Qc] at hy ⊢; rw [par_flip, hy, zmod2_add_one_add_one]

theorem card_Qc {n : ℕ} (hn : 1 ≤ n) (ε : ZMod 2) : (Qc (n := n) ε).card = 2 ^ (n - 1) := by
  have h1 := card_Qc_eq (n := n) ⟨0, hn⟩ ε
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vertex n)))
    (fun x => par x = ε)
  have h3 : (Finset.univ.filter (fun x : Vertex n => ¬ par x = ε)) = Qc (ε + 1) := by
    ext x; rw [mem_Qc]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod2_ne_iff _ _
  rw [h3, card_vertex] at h2
  change (Qc ε).card + (Qc (ε + 1)).card = 2 ^ n at h2
  have h4 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem diff_two {n : ℕ} {x y : Vertex n} (hxy : x ≠ y) (hp : par x = par y) :
    ∃ i j, i ≠ j ∧ x i ≠ y i ∧ x j ≠ y j := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h; push_neg at h; exact hxy (funext h)
  by_contra hc
  push_neg at hc
  have : y = flip x i := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [flip_apply_self]; cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [flip_apply_ne _ hj]
      by_contra hne
      exact hi (hc j i hj (Ne.symm hne))
  rw [this, par_flip] at hp
  exact zmod2_add_one_ne _ hp.symm

theorem free_of_two {n : ℕ} {t : Term n} {x y : Vertex n} (hx : x ∈ t.denote)
    (hy : y ∈ t.denote) {i : Fin n} (hi : x i ≠ y i) : t i = none := by
  rw [mem_term] at hx hy
  rcases hx i with h | h
  · exact h
  · rcases hy i with h' | h'
    · exact h'
    · rw [h] at h'; exact absurd (Option.some_injective _ h') hi

theorem flip_mem_term {n : ℕ} {t : Term n} {x : Vertex n} (hx : x ∈ t.denote) {i : Fin n}
    (hi : t i = none) : flip x i ∈ t.denote := by
  rw [mem_term] at hx ⊢
  intro j
  by_cases hj : j = i
  · subst hj; left; exact hi
  · rw [flip_apply_ne _ hj]; exact hx j

theorem lit_add_free {n : ℕ} (t : Term n) :
    t.literals + (Finset.univ.filter (fun i => t i = none)).card = n := by
  unfold Term.literals
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => t i ≠ none)
  simp only [ne_eq, not_not, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem term_nonempty {n : ℕ} (t : Term n) : ∃ x, x ∈ t.denote :=
  ⟨fun i => (t i).getD false, by
    rw [mem_term]; intro i; cases h : t i <;> simp [h]⟩

/-- Lower bounds for a DNF of a parity class plus at most the point `v`. -/
theorem GLB {n : ℕ} (ε : ZMod 2) (v : Vertex n) (hv : par v ≠ ε) (s : Finset (Vertex n))
    (hQ : ∀ x, par x = ε → x ∈ s) (hA : ∀ y ∈ s, par y ≠ ε → y = v)
    (d : DNF n) (hd : d.denote = s) :
    (Qc (n := n) ε).card ≤ d.card ∧
      n * (Qc (n := n) ε).card ≤ (∑ t ∈ d, t.literals) + (if v ∈ s then n else 0) := by
  classical
  have hex : ∀ x ∈ Qc (n := n) ε, ∃ t ∈ d, x ∈ t.denote := by
    intro x hx
    rw [mem_Qc] at hx
    have := hQ x hx
    rw [← hd, mem_dnf] at this
    exact this
  let c : Vertex n → Term n := fun x =>
    if h : ∃ t ∈ d, x ∈ t.denote then h.choose else fun _ => none
  have hc : ∀ x ∈ Qc (n := n) ε, c x ∈ d ∧ x ∈ (c x).denote := by
    intro x hx
    have h := hex x hx
    simp only [c, dif_pos h]
    exact h.choose_spec
  have hsub : ∀ t ∈ d, t.denote ⊆ s := by
    intro t ht y hy; rw [← hd, mem_dnf]; exact ⟨t, ht, hy⟩
  -- a free coordinate of a term through a point of the class leads to `v`
  have K : ∀ t ∈ d, ∀ x ∈ t.denote, par x = ε → ∀ i, t i = none → flip x i = v ∧ v ∈ s := by
    intro t ht x hx hpx i hi
    have hm := hsub t ht (flip_mem_term hx hi)
    have : flip x i = v := hA _ hm (by rw [par_flip, hpx]; exact zmod2_add_one_ne ε)
    exact ⟨this, this ▸ hm⟩
  have hinj : Set.InjOn c (Qc (n := n) ε) := by
    intro x hx y hy hxy
    by_contra hne
    have hpx := (mem_Qc _ _).1 hx
    have hpy := (mem_Qc _ _).1 hy
    obtain ⟨i, j, hij, hi, hj⟩ := diff_two hne (by rw [hpx, hpy])
    have hy' : y ∈ (c x).denote := by rw [hxy]; exact (hc y hy).2
    have fi := free_of_two (hc x hx).2 hy' hi
    have fj := free_of_two (hc x hx).2 hy' hj
    have k1 := (K _ (hc x hx).1 x (hc x hx).2 hpx i fi).1
    have k2 := (K _ (hc x hx).1 x (hc x hx).2 hpx j fj).1
    exact hij (flip_inj x (k1.trans k2.symm))
  refine ⟨?_, ?_⟩
  · exact Finset.card_le_card_of_injOn c (fun x hx => (hc x hx).1) hinj
  · let ind : Vertex n → ℕ := fun x => if v ∈ s ∧ ∃ i, x = flip v i then 1 else 0
    have hlit : ∀ x ∈ Qc (n := n) ε, n ≤ (c x).literals + ind x := by
      intro x hx
      have hpx := (mem_Qc _ _).1 hx
      have h1 := lit_add_free (c x)
      have hF : ∀ i ∈ Finset.univ.filter (fun i => c x i = none), flip x i = v ∧ v ∈ s :=
        fun i hi => K _ (hc x hx).1 x (hc x hx).2 hpx i (Finset.mem_filter.1 hi).2
      have hle : (Finset.univ.filter (fun i => c x i = none)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        exact flip_inj x ((hF i hi).1.trans (hF j hj).1.symm)
      by_cases hemp : (Finset.univ.filter (fun i => c x i = none)).card = 0
      · omega
      · obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hemp)
        have := hF i hi
        have hind : ind x = 1 := by
          simp only [ind]
          rw [if_pos ⟨this.2, i, by rw [← this.1, flip_flip]⟩]
        omega
    have hsum1 : n * (Qc (n := n) ε).card ≤ ∑ x ∈ Qc (n := n) ε, ((c x).literals + ind x) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hlit
    have hsum2 : ∑ x ∈ Qc (n := n) ε, (c x).literals ≤ ∑ t ∈ d, t.literals := by
      rw [← Finset.sum_image (f := Term.literals) hinj]
      exact Finset.sum_le_sum_of_subset (fun t ht => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht; exact (hc x hx).1)
    have hsum3 : ∑ x ∈ Qc (n := n) ε, ind x ≤ (if v ∈ s then n else 0) := by
      by_cases hvs : v ∈ s
      · rw [if_pos hvs]
        have : ∑ x ∈ Qc (n := n) ε, ind x =
            ((Qc (n := n) ε).filter (fun x => v ∈ s ∧ ∃ i, x = flip v i)).card := by
          rw [Finset.card_filter]
        rw [this]
        calc _ ≤ (Finset.univ.image (flip v)).card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨_, _, i, rfl⟩ := Finset.mem_filter.1 hx
              exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
      · rw [if_neg hvs]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro x _
        simp only [ind]
        rw [if_neg (fun h => hvs h.1)]
    rw [Finset.sum_add_distrib] at hsum1
    omega


def sv {n : ℕ} (v : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun x => par x ≠ par v ∨ x = v)

theorem mem_sv {n : ℕ} (v x : Vertex n) : x ∈ sv v ↔ par x ≠ par v ∨ x = v := by simp [sv]

theorem zmod2_ne_add_one : ∀ a b : ZMod 2, a ≠ b + 1 ↔ a = b := by decide

theorem mem_T_self {n : ℕ} (x : Vertex n) (P : Prop) [Decidable P] (i : Fin n) :
    x ∈ (if P then edgeTerm x i else pointTerm x).denote := by
  split_ifs
  · exact (mem_edge x i x).2 (Or.inl rfl)
  · exact (mem_point x x).2 rfl

theorem sv_qualifies {n : ℕ} (hn : 1 ≤ n) (v : Vertex n) : Qualifies n (sv v) := by
  classical
  set ε : ZMod 2 := par v + 1 with hε
  have hv : par v ≠ ε := fun h => zmod2_add_one_ne (par v) h.symm
  have hQ : ∀ x, par x = ε → x ∈ sv v := by
    intro x hx; rw [mem_sv]; left; rw [hx]; exact zmod2_add_one_ne _
  have hA : ∀ y ∈ sv v, par y ≠ ε → y = v := by
    intro y hy hpy
    rw [mem_sv] at hy
    rcases hy with h | h
    · exact absurd ((zmod2_ne_add_one _ _).1 hpy) h
    · exact h
  have hQv : ∀ x, x ∈ Qc (n := n) ε ↔ par x ≠ par v := by
    intro x; rw [mem_Qc, hε]; exact (zmod2_ne_iff _ _).symm
  have hcard := card_Qc hn ε
  have hvs : v ∈ sv v := (mem_sv v v).2 (Or.inr rfl)
  set i0 : Fin n := ⟨0, hn⟩
  have hflipQ : ∀ i, flip v i ∈ Qc (n := n) ε := by
    intro i; rw [mem_Qc, par_flip]
  -- size construction
  let T1 : Vertex n → Term n := fun x => if x = flip v i0 then edgeTerm x i0 else pointTerm x
  have hD1 : DNF.denote ((Qc (n := n) ε).image T1) = sv v := by
    ext z
    rw [mem_dnf]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      simp only [T1] at hz
      split_ifs at hz with hxv
      · rcases (mem_edge _ _ _).1 hz with rfl | rfl
        · exact hQ _ ((mem_Qc _ _).1 hx)
        · rw [hxv, flip_flip]; exact hvs
      · rw [(mem_point _ _).1 hz]; exact hQ _ ((mem_Qc _ _).1 hx)
    · intro hz
      rw [mem_sv] at hz
      rcases hz with hz | rfl
      · exact ⟨_, ⟨z, (hQv z).2 hz, rfl⟩, mem_T_self z _ i0⟩
      · refine ⟨_, ⟨flip z i0, hflipQ i0, rfl⟩, ?_⟩
        simp only [T1, if_pos rfl]
        exact (mem_edge _ _ _).2 (Or.inr (flip_flip z i0).symm)
  -- literal construction
  let T2 : Vertex n → Term n := fun x =>
    if h : ∃ i, x = flip v i then edgeTerm x h.choose else pointTerm x
  have hT2 : ∀ x, (∃ i, x = flip v i) → ∃ k, T2 x = edgeTerm x k ∧ flip x k = v := by
    intro x h
    refine ⟨h.choose, by simp only [T2, dif_pos h], ?_⟩
    have hs : x = flip v h.choose := h.choose_spec
    generalize h.choose = k at hs ⊢
    subst hs; exact flip_flip v k
  have hT2' : ∀ x, ¬ (∃ i, x = flip v i) → T2 x = pointTerm x := by
    intro x h; simp only [T2, dif_neg h]
  have hD2 : DNF.denote ((Qc (n := n) ε).image T2) = sv v := by
    ext z
    rw [mem_dnf]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      by_cases hxv : ∃ i, x = flip v i
      · obtain ⟨k, hk, hkv⟩ := hT2 x hxv
        rw [hk] at hz
        rcases (mem_edge _ _ _).1 hz with rfl | rfl
        · exact hQ _ ((mem_Qc _ _).1 hx)
        · rw [hkv]; exact hvs
      · rw [hT2' x hxv] at hz
        rw [(mem_point _ _).1 hz]; exact hQ _ ((mem_Qc _ _).1 hx)
    · intro hz
      rw [mem_sv] at hz
      rcases hz with hz | rfl
      · refine ⟨_, ⟨z, (hQv z).2 hz, rfl⟩, ?_⟩
        by_cases hxv : ∃ i, z = flip v i
        · obtain ⟨k, hk, _⟩ := hT2 z hxv
          rw [hk]; exact (mem_edge _ _ _).2 (Or.inl rfl)
        · rw [hT2' z hxv]; exact (mem_point _ _).2 rfl
      · refine ⟨_, ⟨flip z i0, hflipQ i0, rfl⟩, ?_⟩
        obtain ⟨k, hk, hkv⟩ := hT2 (flip z i0) ⟨i0, rfl⟩
        rw [hk]
        exact (mem_edge _ _ _).2 (Or.inr hkv.symm)
  -- lower bounds
  have hlow := fun d (hd : DNF.denote d = sv v) => GLB ε v hv (sv v) hQ hA d hd
  -- literal count of the construction
  have hlitT2 : ∀ x, (T2 x).literals + (if ∃ i, x = flip v i then 1 else 0) = n := by
    intro x
    by_cases hxv : ∃ i, x = flip v i
    · obtain ⟨k, hk, _⟩ := hT2 x hxv
      rw [hk, lit_edge, if_pos hxv]; omega
    · rw [hT2' x hxv, lit_point, if_neg hxv]; rfl
  have hind : ∑ x ∈ Qc (n := n) ε, (if ∃ i, x = flip v i then 1 else 0) = n := by
    rw [Finset.sum_boole]
    have : (Qc (n := n) ε).filter (fun x => ∃ i, x = flip v i) = Finset.univ.image (flip v) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨hflipQ i, i, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun i j h => flip_inj v h)]
    simp
  have hsumT2 : ∑ x ∈ Qc (n := n) ε, (T2 x).literals + n = n * (Qc (n := n) ε).card := by
    have h := Finset.sum_congr (s₁ := Qc (n := n) ε) rfl (fun x _ => hlitT2 x)
    rw [Finset.sum_add_distrib, hind, Finset.sum_const, smul_eq_mul, mul_comm] at h
    exact h
  have hlitD2 : DNF.literals ((Qc (n := n) ε).image T2) ≤ ∑ x ∈ Qc (n := n) ε, (T2 x).literals :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have hlb2 := (hlow _ hD2).2
  rw [if_pos hvs] at hlb2
  have hD1card : ((Qc (n := n) ε).image T1).card ≤ (Qc (n := n) ε).card := Finset.card_image_le
  have hlb1 := (hlow _ hD1).1
  have hQpos : 1 ≤ (Qc (n := n) ε).card := by rw [hcard]; exact Nat.one_le_two_pow
  refine ⟨⟨⟨_, hD1, ?_⟩, ?_⟩, ⟨⟨_, hD2, ?_⟩, ?_⟩⟩
  · rw [← hcard]; omega
  · rintro k ⟨d, hd, rfl⟩; rw [← hcard]; exact (hlow d hd).1
  · rw [← hcard, Nat.mul_sub_one]
    change ∑ t ∈ (Qc (n := n) ε).image T2, t.literals = _
    change ∑ t ∈ (Qc (n := n) ε).image T2, t.literals ≤ _ at hlitD2
    omega
  · rintro k ⟨d, hd, rfl⟩
    have := (hlow d hd).2
    rw [if_pos hvs] at this
    rw [← hcard, Nat.mul_sub_one]
    change n * _ ≤ ∑ t ∈ d, t.literals + n at this
    change _ ≤ ∑ t ∈ d, t.literals
    omega


def noneTerm (n : ℕ) : Term n := fun _ => none

theorem mem_noneTerm {n : ℕ} (z : Vertex n) : z ∈ (noneTerm n).denote := by
  rw [mem_term]; intro i; left; rfl

theorem lit_noneTerm (n : ℕ) : (noneTerm n).literals = 0 := by
  simp [Term.literals, noneTerm]

theorem denote_univ (n : ℕ) : DNF.denote ({noneTerm n} : DNF n) = Finset.univ := by
  ext z; rw [mem_dnf_single]; simp [mem_noneTerm]

theorem literals_single {n : ℕ} (t : Term n) : DNF.literals ({t} : DNF n) = t.literals := by
  simp [DNF.literals]

theorem two_extra {m : ℕ} (hm2 : 2 ≤ m) (s : Finset (Vertex (m + 1))) (ε : ZMod 2)
    (hQ : ∀ x, par x = ε → x ∈ s) (a b : Vertex (m + 1)) (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (hpa : par a ≠ ε) (hpb : par b ≠ ε) (hcardQ : (Qc (n := m + 1) ε).card = 2 ^ m)
    (hlitlb : ∀ d : DNF (m + 1), d.denote = s → (m + 1) * (2 ^ m - 1) ≤ d.literals) : False := by
  classical
  let F : Vertex (m + 1) → Finset (Fin (m + 1)) := fun x => Finset.univ.filter (fun i => flip x i ∈ s)
  let T3 : Vertex (m + 1) → Term (m + 1) := fun x =>
    if h : (F x).Nonempty then edgeTerm x ((F x).min' h) else pointTerm x
  have hT3e : ∀ x (h : (F x).Nonempty), T3 x = edgeTerm x ((F x).min' h) := by
    intro x h; simp only [T3, dif_pos h]
  have hT3p : ∀ x, ¬ (F x).Nonempty → T3 x = pointTerm x := by
    intro x h; simp only [T3, dif_neg h]
  have hD3 : DNF.denote ((Qc (n := m + 1) ε).image T3) = s := by
    ext z
    rw [mem_dnf]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      have hxs := hQ x ((mem_Qc _ _).1 hx)
      by_cases h : (F x).Nonempty
      · rw [hT3e x h] at hz
        rcases (mem_edge _ _ _).1 hz with rfl | rfl
        · exact hxs
        · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
      · rw [hT3p x h] at hz; rw [(mem_point _ _).1 hz]; exact hxs
    · intro hz
      by_cases hpz : par z = ε
      · refine ⟨_, ⟨z, (mem_Qc _ _).2 hpz, rfl⟩, ?_⟩
        by_cases h : (F z).Nonempty
        · rw [hT3e z h]; exact (mem_edge _ _ _).2 (Or.inl rfl)
        · rw [hT3p z h]; exact (mem_point _ _).2 rfl
      · have hx : flip z 0 ∈ Qc (n := m + 1) ε := by
          rw [mem_Qc, par_flip]; exact ((zmod2_ne_iff _ _).1 hpz ▸ zmod2_add_one_add_one ε)
        refine ⟨_, ⟨flip z 0, hx, rfl⟩, ?_⟩
        have h0 : (0 : Fin (m + 1)) ∈ F (flip z 0) := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; rw [flip_flip]; exact hz
        have h : (F (flip z 0)).Nonempty := ⟨0, h0⟩
        have hmin : (F (flip z 0)).min' h = 0 :=
          le_antisymm (Finset.min'_le _ _ h0) (Fin.zero_le _)
        rw [hT3e _ h, hmin]
        exact (mem_edge _ _ _).2 (Or.inr (flip_flip z 0).symm)
  have hlitT3 : ∀ x, (T3 x).literals + (if (F x).Nonempty then 1 else 0) = m + 1 := by
    intro x
    by_cases h : (F x).Nonempty
    · rw [hT3e x h, lit_edge, if_pos h]; omega
    · rw [hT3p x h, lit_point, if_neg h]
  -- many class points have a neighbour among the extra points
  obtain ⟨i0, i1, hi01, hai0, hai1⟩ := diff_two hab (by
    rw [(zmod2_ne_iff _ _).1 hpa, (zmod2_ne_iff _ _).1 hpb])
  obtain ⟨j, hj⟩ : ((Finset.univ.erase i0).erase i1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _)]
    · simp; omega
    · exact Finset.mem_erase.2 ⟨Ne.symm hi01, Finset.mem_univ _⟩
  have hj0 : j ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
  have hj1 : j ≠ i1 := (Finset.mem_erase.1 hj).1
  have hnotin : flip b j ∉ Finset.univ.image (flip a) := by
    rintro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hm
    have e0 := congrFun hi i0
    have e1 := congrFun hi i1
    rw [flip_apply_ne _ (Ne.symm hj0)] at e0
    rw [flip_apply_ne _ (Ne.symm hj1)] at e1
    have k0 : i = i0 := by
      by_contra hne; rw [flip_apply_ne _ (Ne.symm hne)] at e0; exact hai0 e0
    have k1 : i = i1 := by
      by_contra hne; rw [flip_apply_ne _ (Ne.symm hne)] at e1; exact hai1 e1
    exact hi01 (k0.symm.trans k1)
  have hsubG : insert (flip b j) (Finset.univ.image (flip a)) ⊆
      (Qc (n := m + 1) ε).filter (fun x => (F x).Nonempty) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter, mem_Qc]
    rcases hx with rfl | hx
    · refine ⟨by rw [par_flip, (zmod2_ne_iff _ _).1 hpb, zmod2_add_one_add_one], j, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; rw [flip_flip]; exact hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨by rw [par_flip, (zmod2_ne_iff _ _).1 hpa, zmod2_add_one_add_one], i, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; rw [flip_flip]; exact ha
  have hcardG : (insert (flip b j) (Finset.univ.image (flip a))).card = m + 2 := by
    rw [Finset.card_insert_of_notMem hnotin,
      Finset.card_image_of_injective _ (fun i k h => flip_inj a h)]
    simp
  have hind : m + 2 ≤ ∑ x ∈ Qc (n := m + 1) ε, (if (F x).Nonempty then 1 else 0) := by
    rw [Finset.sum_boole]
    rw [← hcardG]; exact_mod_cast Finset.card_le_card hsubG
  have hsum : ∑ x ∈ Qc (n := m + 1) ε, (T3 x).literals +
      ∑ x ∈ Qc (n := m + 1) ε, (if (F x).Nonempty then 1 else 0) = (m + 1) * 2 ^ m := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => hlitT3 x), Finset.sum_const,
      smul_eq_mul, hcardQ, mul_comm]
  have hle : DNF.literals ((Qc (n := m + 1) ε).image T3) ≤
      ∑ x ∈ Qc (n := m + 1) ε, (T3 x).literals :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have hlb := hlitlb _ hD3
  have hlitv : (m + 1) * (2 ^ m - 1) = (m + 1) * 2 ^ m - (m + 1) := Nat.mul_sub_one _ _
  have hN : 2 * (m + 1) ≤ (m + 1) * 2 ^ m := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  omega

theorem converse {m : ℕ} (hm : 1 ≤ m) (s : Finset (Vertex (m + 1)))
    (hs : Qualifies (m + 1) s) : ∃ v, s = sv v := by
  classical
  obtain ⟨⟨_, hsize'⟩, ⟨⟨dl, hdl, hdlv⟩, hlitlb'⟩⟩ := hs
  simp only [Nat.add_sub_cancel] at hsize' hlitlb' hdlv
  have hsize : ∀ d : DNF (m + 1), d.denote = s → 2 ^ m ≤ d.card :=
    fun d hd => hsize' ⟨d, hd, rfl⟩
  have hlitlb : ∀ d : DNF (m + 1), d.denote = s → (m + 1) * (2 ^ m - 1) ≤ d.literals :=
    fun d hd => hlitlb' ⟨d, hd, rfl⟩
  have hpow : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  -- Step A: the function contains a whole parity class
  obtain ⟨ε, hQ⟩ : ∃ ε : ZMod 2, ∀ x, par x = ε → x ∈ s := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨e, he0, he⟩ := hcon 0
    obtain ⟨o, ho1, ho⟩ := hcon 1
    obtain ⟨d, hd, hc⟩ := bound_L m s e o he ho (by rw [he0, ho1]; decide)
    have := hsize d hd
    omega
  have hcardQ : (Qc (n := m + 1) ε).card = 2 ^ m := by
    rw [card_Qc (by omega)]; rfl
  have hcardQ' : (Qc (n := m + 1) (ε + 1)).card = 2 ^ m := by
    rw [card_Qc (by omega)]; rfl
  set A := s.filter (fun y => par y ≠ ε) with hAdef
  have hmemA : ∀ y, y ∈ A ↔ y ∈ s ∧ par y ≠ ε := by intro y; simp [A]
  have hN : (m + 1) ≤ (m + 1) * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
  have hlitv : (m + 1) * (2 ^ m - 1) = (m + 1) * 2 ^ m - (m + 1) := Nat.mul_sub_one _ _
  -- B1: some point of the other class
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have hAe' : ∀ y ∈ s, par y = ε := by
      intro y hy; by_contra h
      have : y ∈ A := (hmemA y).2 ⟨hy, h⟩
      rw [hAe] at this; simp at this
    let w : Vertex (m + 1) := fun _ => false
    let v : Vertex (m + 1) := if par w ≠ ε then w else flip w 0
    have hv : par v ≠ ε := by
      simp only [v]
      split_ifs with h
      · exact h
      · push_neg at h; rw [par_flip, h]; exact zmod2_add_one_ne ε
    have hvs : v ∉ s := fun h => hv (hAe' v h)
    have := (GLB ε v hv s hQ (fun y hy hpy => absurd (hAe' y hy) hpy) dl hdl).2
    rw [if_neg hvs, hcardQ] at this
    change (m + 1) * 2 ^ m ≤ dl.literals + 0 at this
    omega
  -- B2: at most one point of the other class
  have hAle : A.card ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
    have hpa := ((hmemA a).1 ha).2
    have hpb := ((hmemA b).1 hb).2
    by_cases hm1 : m = 1
    · subst hm1
      have hsU : s = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro z
        by_cases hz : par z = ε
        · exact hQ z hz
        · have hsub : ({a, b} : Finset (Vertex 2)) ⊆ Qc (ε + 1) := by
            intro y hy
            rw [Finset.mem_insert, Finset.mem_singleton] at hy
            rw [mem_Qc]
            rcases hy with rfl | rfl
            · exact (zmod2_ne_iff _ _).1 hpa
            · exact (zmod2_ne_iff _ _).1 hpb
          have heq := Finset.eq_of_subset_of_card_le hsub (by
            rw [hcardQ', Finset.card_pair hab]; rfl)
          have hzQ : z ∈ Qc (n := 2) (ε + 1) := (mem_Qc _ _).2 ((zmod2_ne_iff _ _).1 hz)
          rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hzQ
          rcases hzQ with rfl | rfl
          · exact ((hmemA _).1 ha).1
          · exact ((hmemA _).1 hb).1
      have := hlitlb {noneTerm 2} (by rw [denote_univ, hsU])
      rw [literals_single, lit_noneTerm] at this
      norm_num at this
    · have hm2 : 2 ≤ m := by omega
      exact two_extra hm2 s ε hQ a b hab (((hmemA a).1 ha).1) (((hmemA b).1 hb).1) hpa hpb hcardQ
        (hlitlb)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm hAle (Finset.card_pos.2 hAne))
  have hvA : v ∈ A := by rw [hv]; exact Finset.mem_singleton_self v
  have hpv := ((hmemA v).1 hvA).2
  refine ⟨v, ?_⟩
  ext z
  rw [mem_sv]
  have hpv' : par v = ε + 1 := (zmod2_ne_iff _ _).1 hpv
  constructor
  · intro hz
    by_cases hpz : par z = ε
    · left; rw [hpz, hpv']; exact fun h => zmod2_add_one_ne ε h.symm
    · right
      have : z ∈ A := (hmemA z).2 ⟨hz, hpz⟩
      rw [hv] at this; exact Finset.mem_singleton.1 this
  · rintro (hz | rfl)
    · apply hQ
      rw [hpv'] at hz
      exact (zmod2_ne_add_one _ _).1 hz
    · exact ((hmemA _).1 hvA).1


theorem qual_one_univ : Qualifies 1 (Finset.univ : Finset (Vertex 1)) := by
  classical
  refine ⟨⟨⟨{noneTerm 1}, denote_univ 1, rfl⟩, ?_⟩, ⟨⟨{noneTerm 1}, denote_univ 1, ?_⟩, ?_⟩⟩
  · rintro k ⟨d, hd, rfl⟩
    show 1 ≤ d.card
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    have : (fun _ => false : Vertex 1) ∈ (∅ : DNF 1).denote := by rw [hd]; exact Finset.mem_univ _
    exact mem_dnf_empty _ this
  · rw [literals_single, lit_noneTerm]; rfl
  · rintro k ⟨d, hd, rfl⟩
    exact Nat.zero_le _

theorem qual_one_unique (s : Finset (Vertex 1)) (hs : Qualifies 1 s) : s = Finset.univ := by
  classical
  obtain ⟨⟨_, hsize⟩, ⟨⟨d, hd, hlit⟩, _⟩⟩ := hs
  have hc : 1 ≤ d.card := hsize ⟨d, hd, rfl⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hc
  have h0 : t.literals = 0 := by
    have : DNF.literals d = 0 := hlit
    exact (Finset.sum_eq_zero_iff.1 this) t ht
  have hnone : ∀ i, t i = none := by
    intro i
    unfold Term.literals at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have := h0 (Finset.mem_univ i)
    simpa using this
  apply Finset.eq_univ_of_forall
  intro z
  rw [← hd, mem_dnf]
  exact ⟨t, ht, (mem_term t z).2 (fun i => Or.inl (hnone i))⟩

theorem sv_inj {m : ℕ} (hm : 1 ≤ m) {v w : Vertex (m + 1)} (h : sv v = sv w) : v = w := by
  have hv : v ∈ sv w := by rw [← h, mem_sv]; right; rfl
  rw [mem_sv] at hv
  rcases hv with hp | hp
  · exfalso
    have hpw : par w = par v + 1 := (zmod2_ne_iff _ _).1 (Ne.symm hp)
    have k : ∀ i, flip v i = w := by
      intro i
      have hi : flip v i ∈ sv w := by
        rw [← h, mem_sv]; left; rw [par_flip]; exact zmod2_add_one_ne _
      rw [mem_sv] at hi
      rcases hi with hi | hi
      · rw [par_flip, hpw] at hi; exact absurd rfl hi
      · exact hi
    have h01 : (0 : Fin (m + 1)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact h01 (flip_inj v ((k 0).trans (k 1).symm))
  · exact hp

end OMA.X_mo_232311

open OMA.S_mo_232311 OMA.X_mo_232311 in
theorem OMA.solution : type_of% @OMA.S_mo_232311.main := by
  intro n hn
  split_ifs with h1
  · subst h1
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ((qual_one_unique _ a.2).trans (qual_one_unique _ b.2).symm)⟩,
      ⟨⟨_, qual_one_univ⟩⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    let f : Vertex (m + 1) → {s : Finset (Vertex (m + 1)) // Qualifies (m + 1) s} :=
      fun v => ⟨sv v, sv_qualifies (by omega) v⟩
    have hf : Function.Bijective f := by
      refine ⟨fun v w h => sv_inj hm (congrArg Subtype.val h), fun s => ?_⟩
      obtain ⟨v, hv⟩ := converse hm s.1 s.2
      exact ⟨v, Subtype.ext hv.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
    simp
