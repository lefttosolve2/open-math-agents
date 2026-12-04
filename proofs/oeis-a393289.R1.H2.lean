import OMAReductions.R_oeis_a393289_R1

-- Step H2 of oeis-a393289.R1: the upper bound for n = 0 (mod 12).
-- Credit: @L-sky
-- For n = 12 s, a current graph with two circuits gives a triangulation of K_n - C_n, and one handle
-- adds the missing edge of the path complement. The figures for s >= 3 are those of T. Sun,
-- arXiv:1911.05214; n = 12 and n = 24 are explicit rotation systems.

-- ===== Faces

/-!
# Darts and faces of a rotation system of any graph on `Fin n`
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

variable {n : ℕ}

/-- Darts of a graph on `Fin n`. -/
abbrev Darts (E : Fin n → Fin n → Prop) := {p : Fin n × Fin n // E p.1 p.2}

/-- The face-tracing relation of the rotation system `σ`. -/
def frel (E : Fin n → Fin n → Prop) (σ : Fin n → Perm (Fin n)) (p q : Darts E) : Prop :=
  q.1 = (p.1.2, σ p.1.2 p.1.1)

/-- A rotation system of the graph `E`. -/
structure RotOn (E : Fin n → Fin n → Prop) (σ : Fin n → Perm (Fin n)) : Prop where
  symm : ∀ u v, E u v → E v u
  loopless : ∀ v, ¬ E v v
  cycle : ∀ v, (σ v).IsCycle
  mem : ∀ v u, u ∈ (σ v).support ↔ E v u

/-- The face permutation. -/
noncomputable def facePerm {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ) :
    Perm (Darts E) :=
  Equiv.ofBijective
    (fun p => ⟨(p.1.2, σ p.1.2 p.1.1),
      (h.mem _ _).1 (apply_mem_support.2 ((h.mem _ _).2 (h.symm _ _ p.2)))⟩) (by
    apply Finite.injective_iff_bijective.1
    intro p q hpq
    have h' : (p.1.2, σ p.1.2 p.1.1) = (q.1.2, σ q.1.2 q.1.1) := Subtype.ext_iff.1 hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    rw [← h1] at h2
    exact Subtype.ext (Prod.ext ((σ p.1.2).injective h2) h1))

lemma facePerm_val {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ)
    (p : Darts E) : (facePerm h p).1 = (p.1.2, σ p.1.2 p.1.1) := rfl

lemma frel_iff {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)} (h : RotOn E σ)
    (p q : Darts E) : frel E σ p q ↔ q = facePerm h p := by
  rw [Subtype.ext_iff, facePerm_val]
  rfl

/-- Delete the edge `{a, b}`. -/
def del (E : Fin n → Fin n → Prop) (a b : Fin n) (u v : Fin n) : Prop :=
  E u v ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a)

lemma card_darts_del {E : Fin n → Fin n → Prop} (a b : Fin n) (hab : E a b) (hba : E b a)
    (ne : a ≠ b) : Nat.card (Darts E) = Nat.card (Darts (del E a b)) + 2 := by
  have n1 : ¬ del E a b a b := fun h => h.2.1 ⟨rfl, rfl⟩
  have n2 : ¬ del E a b b a := fun h => h.2.2 ⟨rfl, rfl⟩
  let e : Darts (del E a b) ⊕ Fin 2 → Darts E :=
    Sum.elim (fun p => ⟨p.1, p.2.1⟩) ![⟨(a, b), hab⟩, ⟨(b, a), hba⟩]
  have he : Function.Bijective e := by
    constructor
    · rintro (p | i) (q | j) h
      · have := Subtype.ext_iff.1 h
        exact congrArg Sum.inl (Subtype.ext this)
      · have h' := Subtype.ext_iff.1 h
        exfalso
        have hp := p.2
        fin_cases j
        · change p.1 = (a, b) at h'
          rw [h'] at hp; exact n1 hp
        · change p.1 = (b, a) at h'
          rw [h'] at hp; exact n2 hp
      · have h' := Subtype.ext_iff.1 h
        exfalso
        have hq := q.2
        fin_cases i
        · change (a, b) = q.1 at h'
          rw [← h'] at hq; exact n1 hq
        · change (b, a) = q.1 at h'
          rw [← h'] at hq; exact n2 hq
      · have h' := Subtype.ext_iff.1 h
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (Prod.mk.inj h').1 ne
        · exact absurd (Prod.mk.inj h').1 ne.symm
        · rfl
    · rintro ⟨⟨v, u⟩, h⟩
      by_cases h1 : v = a ∧ u = b
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨Sum.inr 0, rfl⟩
      by_cases h2 : v = b ∧ u = a
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨Sum.inr 1, rfl⟩
      exact ⟨Sum.inl ⟨(v, u), h, h1, h2⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective e he, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 2),
    Fintype.card_fin]

/-- A triangulated rotation system has exactly `|darts| / 3` faces. -/
lemma three_mul_faces_of_triangular {E : Fin n → Fin n → Prop} {σ : Fin n → Perm (Fin n)}
    (h : RotOn E σ) (tri : ∀ u v, E u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) :
    3 * Nat.card (Quot (frel E σ)) = Nat.card (Darts E) := by
  have : Fintype (Darts E) := Fintype.ofFinite _
  set f := facePerm h with hf
  have hrel := frel_iff h
  have f3 : ∀ p, f (f (f p)) = p := by
    intro p
    obtain ⟨t1, t2⟩ := tri _ _ p.2
    apply Subtype.ext
    rw [hf, facePerm_val, facePerm_val, facePerm_val, t1]
    exact Prod.ext rfl t2
  have h1 : f ^ 3 = 1 := by
    ext1 p
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply, f3]
  have fne : ∀ p, f p ≠ p := by
    intro p e
    have := congrArg (fun d : Darts E => d.1.1) e
    simp only [hf, facePerm_val] at this
    exact h.loopless p.1.1 (by have := p.2; rwa [‹p.1.2 = p.1.1›] at this)
  have ffne : ∀ p, f (f p) ≠ p := by
    intro p e
    have := congrArg (fun d : Darts E => d.1.1) e
    simp only [hf, facePerm_val] at this
    exact mem_support.1 ((h.mem _ _).2 (h.symm _ _ p.2)) this
  let g : Quot (frel E σ) × Fin 3 → Darts E := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot (frel E σ)) (i : ℕ), Quot.mk _ ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f _ hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ e
      have hcd : c = d := by
        rw [← key c i.val, ← key d j.val]
        exact congrArg _ e
      subst hcd
      have : i = j := by
        have a1 := fne c.out
        have a2 := ffne c.out
        have a3 := fne (f c.out)
        revert e
        fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
          first
            | exact a1 e | exact a1 e.symm | exact a2 e | exact a2 e.symm
            | exact a3 e | exact a3 e.symm
      rw [this]
    · intro q
      have hq : f.SameCycle (Quot.mk (frel E σ) q).out q :=
        (quot_mk_eq_iff f _ hrel _ _).1 (Quot.out_eq _)
      obtain ⟨k, hk⟩ := hq.exists_nat_pow_eq
      refine ⟨(Quot.mk _ q, ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
      change (f ^ (k % 3)) _ = q
      rw [← pow_eq_pow_mod k h1]
      exact hk
  have := Nat.card_eq_of_bijective g hg
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, mul_comm] at this

/-- The lower bound, in the form used by every construction. -/
lemma le_genus (hn : 8 ≤ n) (g t : ℕ) (ht : t ≤ 5)
    (hg : 12 * (g : ℤ) = (n : ℤ) ^ 2 - 9 * n + 14 + 2 * t) : g ≤ genus n := by
  have l := genus_lower_bound n hn
  have c : ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ = (g : ℤ) := by
    rw [Int.ceil_eq_iff]
    have e : 12 * (g : ℚ) = (n : ℚ) ^ 2 - 9 * n + 14 + 2 * t := by exact_mod_cast hg
    have t5 : (t : ℚ) ≤ 5 := by exact_mod_cast ht
    have t0 : (0 : ℚ) ≤ t := Nat.cast_nonneg t
    constructor
    · push_cast; rw [lt_div_iff₀ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith
  rw [c] at l
  exact_mod_cast l

end A393289

-- ===== Handle

/-!
# The handle step and the circulant reduction

* `exact_of_cycle_triangulation`: a triangular rotation system of `K_n - C_n` gives
  `genus n = g0 + 1`, where `12 g0 = n² - 9n + 12`.
* `exact_of_orders`: so do `k` cyclic orders of the differences, `k ∣ n`, satisfying a local
  triangle condition.
* `exact_of_current_graph`: so does a current graph with `k` circuits.
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

variable {n : ℕ}

/-- Enough faces give an upper bound on the genus. -/
lemma upper_of_faces (hn : 8 ≤ n) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) (F g0 : ℕ)
    (hF : F ≤ faces n σ)
    (e : 2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (F : ℤ) = 4 - 4 * (g0 : ℤ)) :
    genus n ≤ g0 := by
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [hk] at e
  have hmemg : genus n ≤ (k + 2 - (n + faces n σ)) / 2 := by
    refine Nat.sInf_le ⟨σ, h, ?_⟩
    rw [hk]
    omega
  omega

/-! ## Inserting a new element into a cycle -/

lemma isCycle_insert {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (hf : f.IsCycle)
    {a x : α} (ha : a ∈ f.support) (hx : x ∉ f.support) :
    (f * swap a x).IsCycle ∧ (f * swap a x).support = insert x f.support := by
  have hfx : f x = x := notMem_support.1 hx
  have hax : a ≠ x := fun e => hx (e ▸ ha)
  have hgx : (f * swap a x) x = f a := by rw [Perm.mul_apply, swap_apply_right]
  have hga : (f * swap a x) a = x := by rw [Perm.mul_apply, swap_apply_left, hfx]
  have hgo : ∀ z, z ≠ a → z ≠ x → (f * swap a x) z = f z := fun z h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hfa : f a ∈ f.support := apply_mem_support.2 ha
  have hfax : f a ≠ x := fun e => hx (e ▸ hfa)
  have orbit : ∀ k : ℕ, (f * swap a x).SameCycle x ((f ^ k) (f a)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Perm.one_apply, ← hgx]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      set z := (f ^ k) (f a) with hz
      have hzs : z ∈ f.support := by rw [hz]; exact pow_apply_mem_support.2 hfa
      have hzx : z ≠ x := fun e => hx (e ▸ hzs)
      by_cases hza : z = a
      · rw [hza, ← hgx]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · rw [← hgo z hza hzx]
        exact sameCycle_apply_right.2 ih
  have all : ∀ z ∈ f.support, (f * swap a x).SameCycle x z := by
    intro z hz
    obtain ⟨k, hk⟩ := (hf.sameCycle (mem_support.1 hfa) (mem_support.1 hz)).exists_nat_pow_eq
    rw [← hk]
    exact orbit k
  have hsupp : (f * swap a x).support = insert x f.support := by
    ext z
    rw [mem_support, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hgx, hfax]
    by_cases hza : z = a
    · subst hza
      simp [hga, hax.symm, ha]
    rw [hgo z hza hzx, mem_support]
    simp [hzx]
  refine ⟨⟨x, ?_, fun z hz => ?_⟩, hsupp⟩
  · rw [hgx]; exact hfax
  · have : z ∈ insert x f.support := by rw [← hsupp]; exact mem_support.2 hz
    rcases Finset.mem_insert.1 this with rfl | h
    · exact SameCycle.refl _ _
    · exact all z h

/-! ## The handle step -/

/-- Adjacency in the complement of the Hamiltonian cycle 0, 1, …, n-1. -/
def adjc (n : ℕ) (u v : Fin n) : Prop :=
  adj n u v ∧ ¬ (u.val = 0 ∧ v.val = n - 1) ∧ ¬ (u.val = n - 1 ∧ v.val = 0)

lemma adjc_symm {u v : Fin n} (h : adjc n u v) : adjc n v u :=
  ⟨adj_symm h.1, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩

open Classical in
theorem exact_of_cycle_triangulation (hn : 8 ≤ n) (σ : Fin n → Perm (Fin n))
    (hc : ∀ v, (σ v).IsCycle)
    (hs : ∀ v u, u ∈ (σ v).support ↔ adjc n v u)
    (tri : ∀ u v, adjc n u v → σ (σ v u) v = u ∧ σ u (σ v u) = v)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  have : Fintype (Dart n) := Fintype.ofFinite _
  set z : Fin n := ⟨0, by omega⟩ with hz
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have hzl : z ≠ l := by simp [hz, hl, Fin.ext_iff]; omega
  have hadj : adj n z l := by
    refine ⟨hzl, ?_, ?_⟩ <;> simp [hz, hl] <;> omega
  have hnz : ¬ adjc n z l := fun h => h.2.1 ⟨rfl, rfl⟩
  have hnl : ¬ adjc n l z := fun h => hnz (adjc_symm h)
  obtain ⟨a, haz, -⟩ := hc z
  obtain ⟨b, hbl, -⟩ := hc l
  have ha : a ∈ (σ z).support := mem_support.2 haz
  have hb : b ∈ (σ l).support := mem_support.2 hbl
  have haz' : adjc n z a := (hs _ _).1 ha
  have hbl' : adjc n l b := (hs _ _).1 hb
  have hal : a ≠ l := fun e => hnz (e ▸ haz')
  have hbz : b ≠ z := fun e => hnl (e ▸ hbl')
  have hlz : l ∉ (σ z).support := fun h => hnz ((hs _ _).1 h)
  have hzl' : z ∉ (σ l).support := fun h => hnl ((hs _ _).1 h)
  set τ : Fin n → Perm (Fin n) :=
    Function.update (Function.update σ z (σ z * swap a l)) l (σ l * swap b z) with hτ
  have τz : τ z = σ z * swap a l := by
    rw [hτ, Function.update_of_ne hzl, Function.update_self]
  have τl : τ l = σ l * swap b z := by rw [hτ, Function.update_self]
  have τo : ∀ v, v ≠ z → v ≠ l → τ v = σ v := fun v h1 h2 => by
    rw [hτ, Function.update_of_ne h2, Function.update_of_ne h1]
  -- `τ` is a rotation system of the path complement
  have eqc : adjc n = del (adj n) z l := by
    funext u v
    simp [adjc, del, hz, hl, Fin.ext_iff]
  have adj_split : ∀ v u, adj n v u ↔ adjc n v u ∨ (v = z ∧ u = l) ∨ (v = l ∧ u = z) := by
    intro v u
    rw [eqc]
    unfold del
    constructor
    · intro e
      by_cases h1 : v = z ∧ u = l
      · exact .inr (.inl h1)
      by_cases h2 : v = l ∧ u = z
      · exact .inr (.inr h2)
      exact .inl ⟨e, h1, h2⟩
    · rintro (e | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact e.1
      · rw [e1, e2]; exact hadj
      · rw [e1, e2]; exact adj_symm hadj
  have hτrot : IsRot n τ := by
    intro v
    by_cases h1 : v = z
    · subst v
      obtain ⟨c, s⟩ := isCycle_insert (σ z) (hc z) ha hlz
      rw [τz]
      refine ⟨c, ?_⟩
      rw [s]
      ext u
      rw [Finset.mem_insert, Finset.mem_filter, hs, adj_split]
      simp [hzl, or_comm]
    by_cases h2 : v = l
    · subst v
      obtain ⟨c, s⟩ := isCycle_insert (σ l) (hc l) hb hzl'
      rw [τl]
      refine ⟨c, ?_⟩
      rw [s]
      ext u
      rw [Finset.mem_insert, Finset.mem_filter, hs, adj_split]
      simp [hzl.symm, or_comm]
    rw [τo v h1 h2]
    refine ⟨hc v, ?_⟩
    ext u
    rw [Finset.mem_filter, hs, adj_split]
    simp [h1, h2]
  -- old darts and old faces; `K_n - C_n` is `K_n - P_n` with one edge deleted
  have h : RotOn (adjc n) σ := ⟨fun _ _ => adjc_symm, fun _ e => e.1.1 rfl, hc, hs⟩
  set f := facePerm h with hf
  let D := Darts (adjc n)
  have : Fintype D := Fintype.ofFinite _
  let r : D → D → Prop := frel (adjc n) σ
  have hrel : ∀ p q : D, r p q ↔ q = f p := frel_iff h
  have fval : ∀ p : D, (f p).1 = (p.1.2, σ p.1.2 p.1.1) := fun _ => rfl
  have next_mem : ∀ p : D, adjc n p.1.2 (σ p.1.2 p.1.1) := fun p => (f p).2
  have hQ3 : 3 * Nat.card (Quot r) = Nat.card D := three_mul_faces_of_triangular h tri
  have hDcard : Nat.card (Dart n) = Nat.card D + 2 := by
    change _ = Nat.card (Darts (adjc n)) + 2
    rw [eqc]
    exact card_darts_del (E := adj n) z l hadj (adj_symm hadj) hzl
  -- the two faces that the handle joins
  let d1 : D := ⟨(a, z), adjc_symm haz'⟩
  let d2 : D := ⟨(b, l), adjc_symm hbl'⟩
  let T1 : Quot r := Quot.mk r d1
  let T2 : Quot r := Quot.mk r d2
  -- every new face maps to an old face, with `T2` merged into `T1`
  let m : Quot r → Quot r := fun c => if c = T2 then T1 else c
  let lab : Dart n → Quot r := fun p =>
    if h : adjc n p.1.1 p.1.2 then m (Quot.mk r ⟨p.1, h⟩) else T1
  have lab_old : ∀ (p : Dart n) (h : adjc n p.1.1 p.1.2), lab p = m (Quot.mk r ⟨p.1, h⟩) :=
    fun p h => dif_pos h
  have lab_new : ∀ p : Dart n, ¬ adjc n p.1.1 p.1.2 → lab p = T1 := fun p h => dif_neg h
  have m1 : m T1 = T1 := by
    unfold m
    split <;> rfl
  have m2 : m T2 = T1 := if_pos rfl
  have step : ∀ p : D, Quot.mk r p = Quot.mk r (f p) := fun p => Quot.sound ((hrel _ _).2 rfl)
  have inv : ∀ p q : Dart n, q.1 = (p.1.2, τ p.1.2 p.1.1) → lab q = lab p := by
    rintro ⟨⟨u, v⟩, hp⟩ ⟨q, hq⟩ e
    change q = (v, τ v u) at e
    subst e
    by_cases hpc : adjc n u v
    · have husupp : u ∈ (σ v).support := (hs _ _).2 (adjc_symm hpc)
      by_cases c1 : v = z ∧ u = a
      · obtain ⟨e1, e2⟩ := c1
        subst v u
        have t : τ z a = l := by rw [τz, Perm.mul_apply, swap_apply_left, notMem_support.1 hlz]
        rw [lab_new _ (by change ¬ adjc n z (τ z a); rw [t]; exact hnz), lab_old _ hpc]
        exact m1.symm
      by_cases c2 : v = l ∧ u = b
      · obtain ⟨e1, e2⟩ := c2
        subst v u
        have t : τ l b = z := by rw [τl, Perm.mul_apply, swap_apply_left, notMem_support.1 hzl']
        rw [lab_new _ (by change ¬ adjc n l (τ l b); rw [t]; exact hnl), lab_old _ hpc]
        exact m2.symm
      have t : τ v u = σ v u := by
        by_cases h1 : v = z
        · subst v
          have hua : u ≠ a := fun e => c1 ⟨rfl, e⟩
          have hul : u ≠ l := fun e => hlz (e ▸ husupp)
          rw [τz, Perm.mul_apply, swap_apply_of_ne_of_ne hua hul]
        by_cases h2 : v = l
        · subst v
          have hub : u ≠ b := fun e => c2 ⟨rfl, e⟩
          have huz : u ≠ z := fun e => hzl' (e ▸ husupp)
          rw [τl, Perm.mul_apply, swap_apply_of_ne_of_ne hub huz]
        rw [τo v h1 h2]
      have hq' : adjc n v (τ v u) := by rw [t]; exact next_mem ⟨(u, v), hpc⟩
      rw [lab_old _ hq', lab_old _ hpc]
      have : (⟨(v, τ v u), hq'⟩ : D) = f ⟨(u, v), hpc⟩ := by
        apply Subtype.ext
        rw [fval]
        exact Prod.ext rfl t
      exact congrArg m (this ▸ (step ⟨(u, v), hpc⟩).symm)
    · rcases (adj_split u v).1 hp with h' | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd h' hpc
      · subst u v
        have t : τ l z = σ l b := by rw [τl, Perm.mul_apply, swap_apply_right]
        have hq' : adjc n l (τ l z) := by rw [t]; exact (hs _ _).1 (apply_mem_support.2 hb)
        rw [lab_old _ hq', lab_new _ hpc]
        have : (⟨(l, τ l z), hq'⟩ : D) = f d2 := by
          apply Subtype.ext
          rw [fval]
          exact Prod.ext rfl t
        change m (Quot.mk r ⟨(l, τ l z), hq'⟩) = T1
        rw [this, ← step d2]
        exact m2
      · subst u v
        have t : τ z l = σ z a := by rw [τz, Perm.mul_apply, swap_apply_right]
        have hq' : adjc n z (τ z l) := by rw [t]; exact (hs _ _).1 (apply_mem_support.2 ha)
        rw [lab_old _ hq', lab_new _ hpc]
        have : (⟨(z, τ z l), hq'⟩ : D) = f d1 := by
          apply Subtype.ext
          rw [fval]
          exact Prod.ext rfl t
        change m (Quot.mk r ⟨(z, τ z l), hq'⟩) = T1
        rw [this, ← step d1]
        exact m1
  have hFnew : Nat.card (Quot r) ≤ faces n τ + 1 := by
    let L : Quot (fun p q : Dart n => q.1 = (p.1.2, τ p.1.2 p.1.1)) → Quot r :=
      Quot.lift lab (fun p q h => (inv p q h).symm)
    let g : Quot (fun p q : Dart n => q.1 = (p.1.2, τ p.1.2 p.1.1)) ⊕ Unit → Quot r :=
      Sum.elim L (fun _ => T2)
    have hg : Function.Surjective g := by
      intro c
      by_cases h : c = T2
      · exact ⟨Sum.inr (), h.symm⟩
      · induction c using Quot.ind with
        | mk p =>
          refine ⟨Sum.inl (Quot.mk _ ⟨p.1, p.2.1⟩), ?_⟩
          change lab ⟨p.1, p.2.1⟩ = Quot.mk r p
          rw [lab_old _ p.2]
          exact if_neg h
    have := Nat.card_le_card_of_surjective g hg
    rwa [Nat.card_sum, Nat.card_unique (α := Unit)] at this
  -- conclude
  have hDz : (Nat.card D : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
    have e : (Nat.card D : ℤ) + 2 = (((n - 1) * (n - 2) : ℕ) : ℤ) := by
      rw [← card_dart (n := n) (by omega), hDcard]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
    push_cast at e
    linear_combination e
  have hup : genus n ≤ g0 + 1 := by
    refine upper_of_faces hn τ hτrot (Nat.card (Quot r) - 1) (g0 + 1) (by omega) ?_
    have hpos : 1 ≤ Nat.card (Quot r) := Nat.card_pos_iff.2 ⟨⟨T1⟩, inferInstance⟩
    have hQ : 3 * (Nat.card (Quot r) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) := by
      rw [← hDz]; exact_mod_cast hQ3
    have hDc : (Nat.card (Dart n) : ℤ) = (Nat.card D : ℤ) + 2 := by exact_mod_cast hDcard
    rw [Nat.cast_sub hpos, hDc, hDz]
    have h6 : 6 * (2 * (n : ℤ) - ((n : ℤ) * ((n : ℤ) - 3) + 2) + 2 * ((Nat.card (Quot r) : ℤ) - 1))
        = 6 * (4 - 4 * ((g0 : ℤ) + 1)) := by
      linear_combination 4 * hQ + 2 * hg
    push_cast
    omega
  have hlow : g0 + 1 ≤ genus n :=
    le_genus hn (g0 + 1) 5 le_rfl (by push_cast; linear_combination hg)
  omega

/-! ## Current graphs with `k` circuits -/

lemma ofNat_val_add {n k : ℕ} [NeZero n] [NeZero k] (hk : k ∣ n) (a b : ZMod n) :
    Fin.ofNat k (a + b).val = Fin.ofNat k a.val + Fin.ofNat k b.val := by
  apply Fin.ext
  rw [Fin.val_add]
  simp only [Fin.val_ofNat]
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hk, Nat.add_mod]

/-- One cyclic order `ρ r` of the differences for each residue `r` modulo `k`, satisfying the
triangle condition, gives a triangulation of `K_n - C_n` invariant under `Z_n`. -/
theorem exact_of_orders (n k : ℕ) [NeZero n] [NeZero k] (hn : 8 ≤ n) (hk : k ∣ n)
    (ρ : Fin k → Perm (ZMod n))
    (hc : ∀ r, (ρ r).IsCycle)
    (hsup : ∀ r d, d ∈ (ρ r).support ↔ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1)
    (tri : ∀ r, ∀ d ∈ (ρ r).support,
      ρ (r + Fin.ofNat k (ρ r d).val) (-(ρ r d)) = d - ρ r d ∧
      ρ (r + Fin.ofNat k d.val) (ρ r d - d) = -d)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  let c : ZMod n → Fin k := fun v => Fin.ofNat k v.val
  let σ : ZMod n → Perm (ZMod n) := fun v => Equiv.addLeft v * ρ (c v) * (Equiv.addLeft v)⁻¹
  have σap : ∀ v u, σ v u = v + ρ (c v) (u - v) := by
    intro v u
    have : (Equiv.addLeft v)⁻¹ u = u - v := by
      change (Equiv.addLeft v).symm u = u - v
      simp [Equiv.addLeft_symm, neg_add_eq_sub]
    simp only [σ, Perm.mul_apply, this, Equiv.coe_addLeft]
  have cadd : ∀ v x, c (v + x) = c v + c x := ofNat_val_add hk
  have msup : ∀ v u, u ∈ (σ v).support ↔ u - v ∈ (ρ (c v)).support := by
    intro v u
    rw [mem_support, mem_support, σap]
    constructor
    · intro h e
      apply h
      rw [e]; ring
    · intro h e
      apply h
      rw [eq_sub_iff_add_eq, add_comm]; exact e
  have scyc : ∀ v, (σ v).IsCycle := fun v => (hc (c v)).conj
  have stri : ∀ v u, u - v ∈ (ρ (c v)).support → σ (σ v u) v = u ∧ σ u (σ v u) = v := by
    intro v u h
    obtain ⟨t1, t2⟩ := tri _ _ h
    set d := u - v with hd
    set e := ρ (c v) d with he
    have hu : u = v + d := by rw [hd]; ring
    have hw : σ v u = v + e := by rw [σap, ← hd, ← he]
    rw [hw]
    constructor
    · rw [σap, cadd, show v - (v + e) = -e by ring, t1, hu]; ring
    · rw [σap, show v + e - u = e - d by rw [hu]; ring, show c u = c v + c d by rw [hu, cadd],
        t2, hu]; ring
  -- `Z_n` is `Fin n`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have one_val : (1 : Fin (m + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have good : ∀ v u : Fin (m + 1), (u - v ≠ 0 ∧ u - v ≠ 1 ∧ u - v ≠ -1) ↔ adjc (m + 1) v u := by
    intro v u
    have hu := u.isLt
    have hv := v.isLt
    have sv : (u - v).val = if v.val ≤ u.val then u.val - v.val else (m + 1) + u.val - v.val := by
      rw [Fin.val_sub]
      split
      · rw [show m + 1 - v.val + u.val = (u.val - v.val) + (m + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have hm : (-1 : Fin (m + 1)).val = m := by
      rw [Fin.val_neg', one_val, Nat.mod_eq_of_lt (by omega)]; omega
    unfold adjc adj
    simp only [Ne, Fin.ext_iff, Fin.val_zero, one_val, hm, sv]
    split <;> omega
  have key : ∀ v u : ZMod (m + 1), u - v ∈ (ρ (c v)).support ↔ adjc (m + 1) v u :=
    fun v u => (hsup _ _).trans (good v u)
  exact exact_of_cycle_triangulation (n := m + 1) hn σ scyc
    (fun v u => (msup v u).trans (key v u))
    (fun u v h => stri v u ((key v u).2 (adjc_symm h)))
    g0 hg

/-- A current graph with `k` circuits: darts `X`; `opp` crosses the edge (fixed points are pendant
edges of order two), `rot` turns at a vertex of degree three, `col` names the circuit. -/
theorem exact_of_current_graph (n k : ℕ) [NeZero n] [NeZero k] (hn : 8 ≤ n) (hk : k ∣ n)
    {X : Type} [Fintype X] [DecidableEq X] (opp rot : Perm X) (cur : X → ZMod n) (col : X → Fin k)
    (opp2 : ∀ x, opp (opp x) = x) (rot3 : ∀ x, rot (rot (rot x)) = x)
    (cur_opp : ∀ x, cur (opp x) = -cur x)
    (kirchhoff : ∀ x, cur x + cur (rot x) + cur (rot (rot x)) = 0)
    (col_next : ∀ x, col (rot (opp x)) = col x)
    (col_opp : ∀ x, col (opp x) = col x + Fin.ofNat k (cur x).val)
    (surj : ∀ r, ∀ d : ZMod n, d ≠ 0 → d ≠ 1 → d ≠ -1 → ∃ x, col x = r ∧ cur x = d)
    (card : Fintype.card X = k * (n - 3))
    (conn : ∀ x y, col x = col y → SameCycle (opp.trans rot : Perm X) x y)
    (g0 : ℕ) (hg : 12 * (g0 : ℤ) = (n : ℤ) ^ 2 - 9 * n + 12) :
    genus n = g0 + 1 := by
  classical
  set π : Perm X := opp.trans rot with hπ
  have πap : ∀ x, π x = rot (opp x) := fun _ => rfl
  set S : Finset (ZMod n) := Finset.univ \ {0, 1, -1} with hS
  have memS : ∀ d : ZMod n, d ∈ S ↔ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1 := by
    intro d; simp [hS]
  have cardS : S.card = n - 3 := by
    have ne : ∀ w : ℤ, w ≠ 0 → -(n : ℤ) < w → w < n → (w : ZMod n) ≠ 0 := fun w w0 l u e =>
      w0 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
        (abs_lt.2 ⟨l, u⟩))
    have a : (0 : ZMod n) ≠ 1 := fun e =>
      ne 1 (by omega) (by omega) (by omega) (by rw [Int.cast_one, ← e])
    have b : (0 : ZMod n) ≠ -1 := fun e =>
      ne (-1) (by omega) (by omega) (by omega) (by rw [Int.cast_neg, Int.cast_one, ← e])
    have c : (1 : ZMod n) ≠ -1 := fun e =>
      ne 2 (by omega) (by omega) (by omega)
        (by rw [Int.cast_ofNat, ← one_add_one_eq_two]; nth_rewrite 2 [e]; exact add_neg_cancel 1)
    have c3 : ({0, 1, -1} : Finset (ZMod n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair c]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨a, b⟩
    rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card n, c3]
  -- each circuit carries every difference exactly once
  set F : Fin k → Finset X := fun r => Finset.univ.filter (col · = r) with hF
  have memF : ∀ r x, x ∈ F r ↔ col x = r := by intro r x; simp [hF]
  have sub : ∀ r, S ⊆ (F r).image cur := by
    intro r d hd
    rw [memS] at hd
    obtain ⟨x, c, e⟩ := surj r d hd.1 hd.2.1 hd.2.2
    exact Finset.mem_image.2 ⟨x, (memF r x).2 c, e⟩
  have ge : ∀ r, n - 3 ≤ (F r).card := fun r =>
    cardS ▸ (Finset.card_le_card (sub r)).trans Finset.card_image_le
  have size : ∀ r, (F r).card = n - 3 := by
    have total : ∑ _r : Fin k, (n - 3) = ∑ r, (F r).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← card,
        ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (col x))
    exact fun r => ((Finset.sum_eq_sum_iff_of_le fun r _ => ge r).1 total r (Finset.mem_univ r)).symm
  have img : ∀ r, (F r).image cur = S := fun r =>
    (Finset.eq_of_subset_of_card_le (sub r) (by
      rw [cardS, ← size r]; exact Finset.card_image_le)).symm
  have inj : ∀ r x y, col x = r → col y = r → cur x = cur y → x = y := by
    intro r x y cx cy e
    have : ((F r).image cur).card = (F r).card := by rw [img, cardS, size]
    exact Finset.card_image_iff.1 this ((memF r x).2 cx) ((memF r y).2 cy) e
  -- one cyclic order of the differences for each circuit
  have keep : ∀ r x, col x = r ↔ col (π x) = r := fun r x => by rw [πap, col_next]
  have build : ∀ r : Fin k, ∃ ρ : Perm (ZMod n), ρ.IsCycle ∧ (∀ d, d ∈ ρ.support ↔ d ∈ S) ∧
      ∀ x, col x = r → ρ (cur x) = cur (π x) := by
    intro r
    set πr : Perm {x // col x = r} := π.subtypePerm (fun x => (keep r x).symm) with hπr
    let f : {x // col x = r} → ZMod n := fun x => cur x.1
    have finj : Function.Injective f := fun x y e => Subtype.ext (inj r _ _ x.2 y.2 e)
    let e : {x // col x = r} ≃ {d // d ∈ Set.range f} := Equiv.ofInjective f finj
    set ρ : Perm (ZMod n) := πr.extendDomain e with hρ
    have app : ∀ x : {x // col x = r}, ρ (f x) = f (πr x) := fun x =>
      extendDomain_apply_image πr e x
    have rng : ∀ d, d ∈ S ↔ d ∈ Set.range f := by
      intro d
      rw [← img r, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, (memF r x).1 hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨x.1, (memF r _).2 x.2, rfl⟩
    have same : ∀ x y : {x // col x = r}, πr.SameCycle x y := fun x y =>
      sameCycle_subtypePerm.2 (conn _ _ (x.2.trans y.2.symm))
    have moved : ∀ x, πr x ≠ x := by
      intro x h
      -- the circuit has more than one dart
      have : (F r).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        have p := (same x ⟨a, (memF r a).1 ha⟩).eq_of_left h
        have q := (same x ⟨b, (memF r b).1 hb⟩).eq_of_left h
        exact congrArg Subtype.val (p.symm.trans q)
      rw [size] at this
      omega
    have cyc : πr.IsCycle := by
      obtain ⟨x, hx⟩ : (F r).Nonempty := Finset.card_pos.1 (by rw [size]; omega)
      exact ⟨⟨x, (memF r x).1 hx⟩, moved _, fun y _ => same _ y⟩
    refine ⟨ρ, cyc.extendDomain e, fun d => ?_, fun x cx => app ⟨x, cx⟩⟩
    rw [mem_support, rng]
    constructor
    · intro h
      by_contra c
      exact h (extendDomain_apply_not_subtype πr e c)
    · rintro ⟨x, rfl⟩
      rw [app]
      exact fun c => moved x (finj c)
  choose ρ ρc ρs ρa using build
  have at_dart : ∀ z, ρ (col z) (cur z) = cur (π z) := fun z => ρa _ z rfl
  refine exact_of_orders n k hn hk ρ ρc (fun r d => (ρs r d).trans (memS d)) (fun r d hd => ?_) g0 hg
  rw [ρs, ← img r, Finset.mem_image] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  rw [memF] at hx
  rw [ρa r x hx]
  set y := opp x with hy
  have xy : x = opp y := by rw [hy, opp2]
  have px : π x = rot y := rfl
  have cx : cur x = -cur y := by rw [xy, cur_opp]
  have h := kirchhoff y
  have cr : col (rot y) = r := by rw [← px]; exact (keep r x).1 hx
  constructor
  · -- the dart leaving along the other end of the next edge
    have c1 : col (opp (π x)) = r + Fin.ofNat k (cur (π x)).val := by rw [col_opp, px, cr]
    rw [← c1, ← cur_opp, at_dart, πap (opp (π x)), opp2, px, cx]
    linear_combination h
  · have eq1 : cur (π x) - cur x = cur (opp (rot (rot y))) := by
      rw [cur_opp, px, cx]
      linear_combination h
    have c2 : col (opp (rot (rot y))) = r + Fin.ofNat k (cur x).val := by
      have a : rot (rot y) = π (opp (rot y)) := by rw [πap, opp2]
      have b : col (rot (rot y)) = col (opp (rot y)) := by
        rw [a]; exact (keep _ (opp (rot y))).1 rfl
      have sum : cur x = cur (rot y) + cur (rot (rot y)) := by rw [cx]; linear_combination -h
      rw [col_opp, b, col_opp, cr, sum, ofNat_val_add hk, add_assoc]
    rw [eq1, ← c2, at_dart, πap, opp2, rot3, cx, neg_neg]

end A393289

-- ===== Small

/-! GENERATED by search/gen_small.py. The cases n = 12 and n = 24. -/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

/-- Sun's triangulation of `K_12 - C_12` (arXiv:1911.05214, appendix). -/
def tab12 : Fin 12 → List (Fin 12) :=
  ![[8, 5, 9, 4, 2, 6, 3, 7, 10],
    [5, 8, 4, 9, 3, 10, 6, 11, 7],
    [6, 0, 4, 11, 8, 10, 5, 7, 9],
    [7, 0, 6, 8, 11, 5, 10, 1, 9],
    [0, 9, 1, 8, 6, 10, 7, 11, 2],
    [9, 0, 8, 1, 7, 2, 10, 3, 11],
    [10, 4, 8, 3, 0, 2, 9, 11, 1],
    [11, 4, 10, 0, 3, 9, 2, 5, 1],
    [4, 1, 5, 0, 10, 2, 11, 3, 6],
    [1, 4, 0, 5, 11, 6, 2, 7, 3],
    [2, 8, 0, 7, 4, 6, 1, 3, 5],
    [3, 8, 2, 4, 7, 1, 6, 9, 5]]

instance : DecidableRel (adjc 12) := fun u v => by unfold adjc adj; infer_instance

theorem small12 : genus 12 = 5 := by
  have nd : ∀ v, (tab12 v).Nodup ∧ 2 ≤ (tab12 v).length := by decide +kernel
  have sp : ∀ v, (tab12 v).formPerm.support = (tab12 v).toFinset := fun v => by
    refine List.support_formPerm_of_nodup _ (nd v).1 (fun x e => ?_)
    have := (nd v).2
    rw [e] at this
    simp at this
  have mem : ∀ v u, u ∈ tab12 v ↔ adjc 12 v u := by decide +kernel
  have tri : ∀ u v, adjc 12 u v →
      (tab12 ((tab12 v).formPerm u)).formPerm v = u ∧
      (tab12 u).formPerm ((tab12 v).formPerm u) = v := by decide +kernel
  exact exact_of_cycle_triangulation (n := 12) (by norm_num) (fun v => (tab12 v).formPerm)
    (fun v => List.isCycle_formPerm (nd v).1 (nd v).2)
    (fun v u => by rw [sp, List.mem_toFinset]; exact mem v u) tri 4 (by norm_num)

def circ24 : ℕ → List (ZMod 24) := fun r => if r = 0 then
  [12, 16, 11, 9, 3, 5, 13, 22, 19, 8, 20, 6, 21, 2, 15, 18, 14, 7, 17, 10, 4]
  else
  [13, 5, 3, 9, 11, 16, 12, 4, 10, 17, 7, 14, 18, 15, 2, 21, 6, 20, 8, 19, 22]

theorem small24 : genus 24 = 32 := by
  have h2 : ∀ r < 2, (circ24 r).Nodup ∧ 2 ≤ (circ24 r).length := by decide +kernel
  have hs : ∀ r < 2, (circ24 r).formPerm.support = (circ24 r).toFinset := fun r hr => by
    refine List.support_formPerm_of_nodup _ (h2 r hr).1 (fun x e => ?_)
    have := (h2 r hr).2
    rw [e] at this
    simp at this
  have mem : ∀ r < 2, ∀ d : ZMod 24, d ∈ circ24 r ↔ d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1 := by decide +kernel
  have tri : ∀ r < 2, ∀ d ∈ circ24 r,
      (circ24 ((r + ((circ24 r).formPerm d).val) % 2)).formPerm (-((circ24 r).formPerm d))
        = d - (circ24 r).formPerm d ∧
      (circ24 ((r + d.val) % 2)).formPerm ((circ24 r).formPerm d - d) = -d := by decide +kernel
  have := exact_of_orders 24 2 (by norm_num) (by norm_num) (fun r => (circ24 r.val).formPerm)
    (fun r => List.isCycle_formPerm (h2 _ r.isLt).1 (h2 _ r.isLt).2)
    (fun r d => by rw [hs _ r.isLt, List.mem_toFinset]; exact mem _ r.isLt d)
    (fun r d hd => by
      rw [hs _ r.isLt, List.mem_toFinset] at hd
      simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
      exact tri _ r.isLt d hd) 31 (by norm_num)
  simpa using this

end A393289

-- ===== CurrentGraph

/-!
# Index-two current graphs with two ladders (Sun, arXiv:1911.05214, Section 6.1)

Both figures for `K_{12s} - C_{12s}` consist of two ladders with `2 s - 4` columns and fourteen
further vertices. Everything about the ladders is proved here once; a figure supplies the finite
data on the fourteen vertices and the currents.
-/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-! ## The ladders -/

namespace Ladder

/-- The finite data of a figure. A fixed dart is `(vertex, position)`; its edge leads either to
another fixed dart or into a ladder, at `(ladder, right end?, side)`. -/
structure Fig where
  /-- columns `j` with `j % 2 = cp l` of ladder `l` turn forwards -/
  cp : Fin 2 → Fin 2
  fopp : Fin 14 × Fin 3 → (Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool)
  port : Fin 2 × Bool × Bool → Fin 14 × Fin 3
  /-- circuit of the pass that enters ladder `l` from the left on a side -/
  cf : Fin 2 → Bool → Fin 2
  /-- the same for passes entering from the right -/
  cb : Fin 2 → Bool → Fin 2
  fcol : Fin 14 × Fin 3 → Fin 2
  /-- the current of a fixed dart is `fa x * s + fb x` -/
  fa : Fin 14 × Fin 3 → ℤ
  fb : Fin 14 × Fin 3 → ℤ
  /-- whether `s` is odd -/
  odd : Bool
  base : Fin 2 → Fin 14 × Fin 3

variable (G : Fig)

def frot (x : Fin 14 × Fin 3) : Fin 14 × Fin 3 := (x.1, x.2 + 1)

/-- The next fixed dart of the same circuit, jumping over a ladder if necessary. -/
def go (x : Fin 14 × Fin 3) : Fin 14 × Fin 3 :=
  match G.fopp x with
  | .inl y => frot y
  | .inr (l, side, b) => frot (G.port (l, !side, xor b G.odd))

/-- The finitely many conditions on a figure. -/
structure Fig.Valid : Prop where
  back : ∀ x y, G.fopp x = .inl y → G.fopp y = .inl x
  into : ∀ x p, G.fopp x = .inr p → G.port p = x
  outof : ∀ p, G.fopp (G.port p) = .inr p
  next : ∀ x y, G.fopp x = .inl y → G.fcol (frot y) = G.fcol x
  left : ∀ l b, G.fcol (G.port (l, false, b)) = G.cf l b
  right : ∀ l b, G.fcol (G.port (l, true, b)) = G.cb l b
  exitf : ∀ l b, G.fcol (frot (G.port (l, true, xor b G.odd))) = G.cf l b
  exitb : ∀ l b, G.fcol (frot (G.port (l, false, xor b G.odd))) = G.cb l b
  walk : ∀ x, ∃ k < 42, (go G)^[k] (G.base (G.fcol x)) = x
  join : ∀ x y, G.fopp x = .inl y → G.fb x + G.fb y = 0 ∧ 12 ∣ G.fa x + G.fa y
  vertex : ∀ v : Fin 14, G.fb (v, 0) + G.fb (v, 1) + G.fb (v, 2) = 0 ∧
    12 ∣ G.fa (v, 0) + G.fa (v, 1) + G.fa (v, 2)
  parity : ∀ x y, G.fopp x = .inl y → ((G.fcol y).val : ℤ)
    = ((G.fcol x).val + G.fa x * (if G.odd then 1 else 0) + G.fb x) % 2
  portparity : ∀ l b, ((G.cb l (xor b G.odd)).val : ℤ)
    = ((G.cf l b).val + G.fa (G.port (l, false, b)) * (if G.odd then 1 else 0)
        + G.fb (G.port (l, false, b))) % 2

abbrev X (s : ℕ) := (Fin 2 × Fin (2 * s - 4) × Bool × Fin 3) ⊕ (Fin 14 × Fin 3)

def ld {s : ℕ} (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) (k : Fin 3) : X s :=
  .inl (l, ⟨j, h⟩, b, k)

/-- Whether the number of backward columns up to `j` is odd. -/
def flipsF (c j : ℕ) : Bool := decide ((j + 1 + c) / 2 % 2 = 1)

/-- Whether the number of forward columns from `j` on is odd. -/
def flipsB (m c j : ℕ) : Bool := decide ((m / 2 - (j + 1 - c) / 2) % 2 = 1)

lemma flipsF_zero (c : Fin 2) : flipsF c.val 0 = decide (0 % 2 ≠ c.val) := by 
  have := Fin.isLt c
  simp only [flipsF, flipsB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

lemma flipsF_succ (c : Fin 2) (j : ℕ) :
    flipsF c.val (j + 1) = xor (flipsF c.val j) (decide ((j + 1) % 2 ≠ c.val)) := by 
      have := Fin.isLt c
      simp only [flipsF, flipsB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipsB_succ (c : Fin 2) (s j : ℕ) (h : j + 1 < 2 * s - 4) :
    flipsB (2 * s - 4) c.val j
      = xor (flipsB (2 * s - 4) c.val (j + 1)) (decide (j % 2 = c.val)) := by 
        have := Fin.isLt c
        simp only [flipsF, flipsB]
        rw [Bool.eq_iff_iff]
        simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
          iff_false]
        omega

lemma flipsB_last (c : Fin 2) (s : ℕ) (h : 3 ≤ s) :
    flipsB (2 * s - 4) c.val (2 * s - 4 - 1) = decide ((2 * s - 4 - 1) % 2 = c.val) := by 
      have := Fin.isLt c
      simp only [flipsF, flipsB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipsF_last (c : Fin 2) (s : ℕ) (h : 3 ≤ s) :
    flipsF c.val (2 * s - 4 - 1) = decide (s % 2 = 1) := by 
      have := Fin.isLt c
      simp only [flipsF, flipsB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipsB_zero (c : Fin 2) (s : ℕ) (h : 3 ≤ s) :
    flipsB (2 * s - 4) c.val 0 = decide (s % 2 = 1) := by 
      have := Fin.isLt c
      simp only [flipsF, flipsB]
      rw [Bool.eq_iff_iff]
      simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
        iff_false]
      omega

lemma flipsB_end (c : Fin 2) (m : ℕ) (h : m % 2 = 0) : flipsB m c.val m = false := by 
  have := Fin.isLt c
  simp only [flipsF, flipsB]
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Bool.false_eq_true,
    iff_false]
  omega

/-- `flipsB` only depends on the parity of `s` and on `j mod 4`. -/
lemma flipsB_mod (c : Fin 2) (s j : ℕ) (h : 3 ≤ s) (hj : j ≤ 2 * s - 4) :
    flipsB (2 * s - 4) c.val j
      = xor (decide (s % 2 = 1)) (decide ((j % 4 + 1 - c.val) / 2 % 2 = 1)) := by
  have := c.isLt
  unfold flipsB
  rw [Bool.eq_iff_iff]
  simp only [Bool.xor_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  omega

lemma flipsF_mod (c j : ℕ) : flipsF c j = decide ((j % 4 + 1 + c) / 2 % 2 = 1) := by
  simp only [flipsF, decide_eq_decide]; omega

/-- The circuit of a ladder dart. -/
def lcol (m : ℕ) (l : Fin 2) (j : ℕ) (b : Bool) (k : Fin 3) : Fin 2 :=
  if k = 0 then G.cf l (xor b (flipsF (G.cp l).val j))
  else if k = 2 then G.cb l (xor b (flipsB m (G.cp l).val j))
  else if j % 2 = (G.cp l).val then G.cb l (xor (!b) (flipsB m (G.cp l).val j))
  else G.cf l (xor (!b) (flipsF (G.cp l).val j))

/-- The current of a ladder dart: `u j` is the current on the top rail entering column `j`,
the bottom rail carries `κ - u j`. -/
def lcur (u : ℕ → ℤ) (κ : ℤ) (j : ℕ) (b : Bool) (k : Fin 3) : ℤ :=
  if b then
    if k = 0 then κ - u (j + 1) else if k = 1 then u (j + 1) - u j else -(κ - u j)
  else
    if k = 0 then u (j + 1) else if k = 1 then u j - u (j + 1) else -u j

section
variable (s : ℕ) (hs : 3 ≤ s)

def turn (l : Fin 2) (j : ℕ) : Fin 3 := if j % 2 = (G.cp l).val then 1 else 2

def rot : Perm (X s) where
  toFun x := match x with
    | .inl (l, j, b, k) => .inl (l, j, b, k + turn G l j.val)
    | .inr y => .inr (frot y)
  invFun x := match x with
    | .inl (l, j, b, k) => .inl (l, j, b, k - turn G l j.val)
    | .inr y => .inr (y.1, y.2 - 1)
  left_inv x := by
    rcases x with ⟨l, j, b, k⟩ | ⟨v, k⟩
    · exact congrArg (fun k => Sum.inl (l, j, b, k)) (add_sub_cancel_right _ _)
    · exact congrArg (fun k => Sum.inr (v, k)) (add_sub_cancel_right _ _)
  right_inv x := by
    rcases x with ⟨l, j, b, k⟩ | ⟨v, k⟩
    · exact congrArg (fun k => Sum.inl (l, j, b, k)) (sub_add_cancel _ _)
    · exact congrArg (fun k => Sum.inr (v, k)) (sub_add_cancel _ _)

def opp (x : X s) : X s :=
  match x with
  | .inl (l, j, b, k) =>
    if k = 1 then .inl (l, j, !b, 1)
    else if k = 0 then
      if h : j.val + 1 < 2 * s - 4 then ld l (j.val + 1) h b 2 else .inr (G.port (l, true, b))
    else
      if h : 0 < j.val then ld l (j.val - 1) (by omega) b 0 else .inr (G.port (l, false, b))
  | .inr y =>
    match G.fopp y with
    | .inl z => .inr z
    | .inr (l, side, b) =>
      ld l (if side then 2 * s - 4 - 1 else 0) (by split <;> omega) b (if side then 0 else 2)

lemma rot_ld (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) (k : Fin 3) :
    rot G s (ld l j h b k) = ld l j h b (k + turn G l j) := rfl

lemma rot_fix (y : Fin 14 × Fin 3) : rot G s (.inr y) = .inr (frot y) := rfl

lemma turn_pos {l : Fin 2} {j : ℕ} (h : j % 2 = (G.cp l).val) : turn G l j = 1 := if_pos h
lemma turn_neg {l : Fin 2} {j : ℕ} (h : j % 2 ≠ (G.cp l).val) : turn G l j = 2 := if_neg h

lemma opp_rung (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) :
    opp G s hs (ld l j h b 1) = ld l j h (!b) 1 := rfl

lemma opp_right (l : Fin 2) (j : ℕ) (h : j + 1 < 2 * s - 4) (b : Bool) :
    opp G s hs (ld l j (by omega) b 0) = ld l (j + 1) h b 2 := dif_pos h

lemma opp_right_end (l : Fin 2) (j : ℕ) (h : j + 1 = 2 * s - 4) (b : Bool) :
    opp G s hs (ld l j (by omega) b 0) = .inr (G.port (l, true, b)) :=
  dif_neg (show ¬ j + 1 < 2 * s - 4 by omega)

lemma opp_left (l : Fin 2) (j : ℕ) (h : j + 1 < 2 * s - 4) (b : Bool) :
    opp G s hs (ld l (j + 1) h b 2) = ld l j (by omega) b 0 := by
  simp [opp, ld, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]

lemma opp_left_end (l : Fin 2) (h : 0 < 2 * s - 4) (b : Bool) :
    opp G s hs (ld l 0 h b 2) = .inr (G.port (l, false, b)) := by
  simp [opp, ld, show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide]

lemma opp_fix {y z : Fin 14 × Fin 3} (h : G.fopp y = .inl z) :
    opp G s hs (.inr y) = .inr z := by
  change (match G.fopp y with
    | .inl z => (.inr z : X s)
    | .inr (l, side, b) => _) = _
  rw [h]

lemma opp_into {y : Fin 14 × Fin 3} {l : Fin 2} {side b : Bool} (h : G.fopp y = .inr (l, side, b)) :
    opp G s hs (.inr y)
      = ld l (if side then 2 * s - 4 - 1 else 0) (by split <;> omega) b (if side then 0 else 2) := by
  change (match G.fopp y with
    | .inl z => (.inr z : X s)
    | .inr (l, side, b) => _) = _
  rw [h]

lemma opp_into_left {y : Fin 14 × Fin 3} {l : Fin 2} {b : Bool} (h : G.fopp y = .inr (l, false, b)) :
    opp G s hs (.inr y) = ld l 0 (by omega) b 2 := opp_into G s hs h

lemma opp_into_right {y : Fin 14 × Fin 3} {l : Fin 2} {b : Bool} (h : G.fopp y = .inr (l, true, b)) :
    opp G s hs (.inr y) = ld l (2 * s - 4 - 1) (by omega) b 0 := opp_into G s hs h

/-- Every dart is a fixed dart or one of the six kinds of ladder darts. -/
lemma cases_dart {P : X s → Prop} (fix : ∀ y, P (.inr y))
    (lad : ∀ l j (h : j < 2 * s - 4) b k, P (ld l j h b k)) : ∀ x, P x := by
  rintro (⟨l, ⟨j, h⟩, b, k⟩ | y)
  · exact lad l j h b k
  · exact fix y

variable (v : G.Valid)
include v

lemma opp_opp (x : X s) : opp G s hs (opp G s hs x) = x := by
  revert x
  refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
  · rcases e : G.fopp y with z | ⟨l, side, b⟩
    · rw [opp_fix G s hs e, opp_fix G s hs (v.back _ _ e)]
    · have p := v.into _ _ e
      cases side
      · rw [opp_into_left G s hs e, opp_left_end, p]
      · rw [opp_into_right G s hs e, opp_right_end G s hs l _ (by omega), p]
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · by_cases c : j + 1 < 2 * s - 4
      · rw [opp_right G s hs l j c, opp_left]
      · rw [opp_right_end G s hs l j (by omega), opp_into_right G s hs (v.outof _)]
        congr 1; omega
    · rw [opp_rung, opp_rung, Bool.not_not]
    · cases j with
      | zero => rw [opp_left_end, opp_into_left G s hs (v.outof _)]
      | succ j => rw [opp_left, opp_right]

def oppP : Perm (X s) := Function.Involutive.toPerm (opp G s hs) (opp_opp G s hs v)

def pi : Perm (X s) := (oppP G s hs v).trans (rot G s)

lemma pi_apply (x : X s) : pi G s hs v x = rot G s (opp G s hs x) := rfl

def col (x : X s) : Fin 2 :=
  match x with
  | .inl (l, j, b, k) => lcol G (2 * s - 4) l j.val b k
  | .inr y => G.fcol y

omit v in
lemma col_ld (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) (k : Fin 3) :
    col G s (ld l j h b k) = lcol G (2 * s - 4) l j b k := rfl

omit v hs in
lemma lcol0 (m : ℕ) (l j b) : lcol G m l j b 0 = G.cf l (xor b (flipsF (G.cp l).val j)) := rfl
omit v hs in
lemma lcol2 (m : ℕ) (l j b) : lcol G m l j b 2 = G.cb l (xor b (flipsB m (G.cp l).val j)) := rfl
omit v hs in
lemma lcol1p (m : ℕ) (l j b) (c : j % 2 = (G.cp l).val) :
    lcol G m l j b 1 = G.cb l (xor (!b) (flipsB m (G.cp l).val j)) := if_pos c
omit v hs in
lemma lcol1n (m : ℕ) (l j b) (c : j % 2 ≠ (G.cp l).val) :
    lcol G m l j b 1 = G.cf l (xor (!b) (flipsF (G.cp l).val j)) := if_neg c

omit v in
lemma odd_eq (ho : G.odd = decide (s % 2 = 1)) : decide (s % 2 = 1) = G.odd := ho.symm

/-- The circuit of a ladder dart only depends on the parity of `s` and on `j mod 4`. -/
def lcolM (o : Bool) (l : Fin 2) (t : ℕ) (b : Bool) (k : Fin 3) : Fin 2 :=
  let f := decide ((t + 1 + (G.cp l).val) / 2 % 2 = 1)
  let g := xor o (decide ((t + 1 - (G.cp l).val) / 2 % 2 = 1))
  if k = 0 then G.cf l (xor b f) else if k = 2 then G.cb l (xor b g)
  else if t % 2 = (G.cp l).val then G.cb l (xor (!b) g) else G.cf l (xor (!b) f)

include hs in
omit v in
lemma lcol_mod (l : Fin 2) (j : ℕ) (hj : j ≤ 2 * s - 4) (b : Bool) (k : Fin 3) :
    lcol G (2 * s - 4) l j b k = lcolM G (decide (s % 2 = 1)) l (j % 4) b k := by
  have e : j % 4 % 2 = j % 2 := Nat.mod_mod_of_dvd _ (by omega)
  unfold lcol lcolM
  rw [flipsF_mod, flipsB_mod _ _ _ hs hj, e]

omit v hs in
lemma rot_pos {l : Fin 2} {j : ℕ} (h : j < 2 * s - 4) (b : Bool) (k : Fin 3)
    (c : j % 2 = (G.cp l).val) : rot G s (ld l j h b k) = ld l j h b (k + 1) := by
  rw [rot_ld, turn_pos G c]

omit v hs in
lemma rot_neg {l : Fin 2} {j : ℕ} (h : j < 2 * s - 4) (b : Bool) (k : Fin 3)
    (c : j % 2 ≠ (G.cp l).val) : rot G s (ld l j h b k) = ld l j h b (k + 2) := by
  rw [rot_ld, turn_neg G c]

omit v hs in
/-- The circuit after entering a column from the left. -/
lemma col_fwd (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) :
    col G s (rot G s (ld l j h b 2))
      = G.cf l (xor b (xor (flipsF (G.cp l).val j) (decide (j % 2 ≠ (G.cp l).val)))) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [rot_pos G s h _ _ c, decide_eq_false (not_not_intro c), Bool.xor_false]
    rfl
  · rw [rot_neg G s h _ _ c, decide_eq_true c]
    change lcol G (2 * s - 4) l j b 1 = _
    rw [lcol1n G _ _ _ _ c]
    cases b <;> cases flipsF (G.cp l).val j <;> rfl

omit v hs in
/-- The circuit after entering a column from the right. -/
lemma col_bwd (l : Fin 2) (j : ℕ) (h : j < 2 * s - 4) (b : Bool) :
    col G s (rot G s (ld l j h b 0))
      = G.cb l (xor b (xor (flipsB (2 * s - 4) (G.cp l).val j)
          (decide (j % 2 = (G.cp l).val)))) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [rot_pos G s h _ _ c, decide_eq_true c]
    change lcol G (2 * s - 4) l j b 1 = _
    rw [lcol1p G _ _ _ _ c]
    cases b <;> cases flipsB (2 * s - 4) (G.cp l).val j <;> rfl
  · rw [rot_neg G s h _ _ c, decide_eq_false c, Bool.xor_false]
    rfl

/-- The circuit is preserved. -/
lemma col_next (ho : G.odd = decide (s % 2 = 1)) (x : X s) :
    col G s (rot G s (opp G s hs x)) = col G s x := by
  have xx : ∀ b o : Bool, xor (xor b o) o = b := by decide
  revert x
  refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
  · rcases e : G.fopp y with z | ⟨l, side, b⟩
    · rw [opp_fix G s hs e, rot_fix]
      exact v.next _ _ e
    · have p := v.into _ _ e
      change _ = G.fcol y
      conv_rhs => rw [← p]
      cases side
      · rw [opp_into_left G s hs e, col_fwd, flipsF_zero, Bool.xor_self, Bool.xor_false, v.left]
      · rw [opp_into_right G s hs e, col_bwd, flipsB_last _ _ hs, Bool.xor_self, Bool.xor_false,
          v.right]
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [col_ld, lcol0]
      by_cases d : j + 1 < 2 * s - 4
      · rw [opp_right G s hs l j d, col_fwd, flipsF_succ, xx]
      · rw [opp_right_end G s hs l j (by omega), rot_fix]
        change G.fcol _ = _
        rw [show j = 2 * s - 4 - 1 by omega, flipsF_last _ _ hs, odd_eq G s ho]
        have := v.exitf l (xor b G.odd)
        rwa [xx] at this
    · rw [opp_rung, col_ld]
      by_cases c : j % 2 = (G.cp l).val
      · rw [rot_pos G s h _ _ c, lcol1p G _ _ _ _ c]
        rfl
      · rw [rot_neg G s h _ _ c, lcol1n G _ _ _ _ c]
        rfl
    · rw [col_ld, lcol2]
      cases j with
      | zero =>
        rw [opp_left_end, rot_fix]
        change G.fcol _ = _
        rw [flipsB_zero _ _ hs, odd_eq G s ho]
        have := v.exitb l (xor b G.odd)
        rwa [xx] at this
      | succ j => rw [opp_left, col_bwd, flipsB_succ _ _ _ h, xx]

/-! ### Each circuit is connected -/

section
variable (z : X s)

abbrev On (x : X s) : Prop := (pi G s hs v).SameCycle z x

lemma by_rot {x y w : X s} (h : On G s hs v z x) (e1 : opp G s hs x = y) (e2 : rot G s y = w) :
    On G s hs v z w := by
  have : pi G s hs v x = w := by rw [pi_apply, e1, e2]
  rw [← this]
  exact sameCycle_apply_right.2 h

/-- Walking into a column from the left. -/
lemma enter_fwd {x : X s} {l : Fin 2} {j : ℕ} {h : j < 2 * s - 4} {b : Bool}
    (a : On G s hs v z x) (e : opp G s hs x = ld l j h b 2) :
    On G s hs v z (ld l j h (xor b (decide (j % 2 ≠ (G.cp l).val))) 0) ∧
      (j % 2 ≠ (G.cp l).val →
        On G s hs v z (ld l j h (!(xor b (decide (j % 2 ≠ (G.cp l).val)))) 1)) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [decide_eq_false (not_not_intro c), Bool.xor_false]
    exact ⟨by_rot G s hs v z a e (rot_pos G s h _ _ c), fun d => absurd c d⟩
  · rw [decide_eq_true c, Bool.xor_true, Bool.not_not]
    have r : On G s hs v z (ld l j h b 1) := by_rot G s hs v z a e (rot_neg G s h _ _ c)
    exact ⟨by_rot G s hs v z r (opp_rung G s hs _ _ _ _) (rot_neg G s h _ _ c), fun _ => r⟩

/-- Walking into a column from the right. -/
lemma enter_bwd {x : X s} {l : Fin 2} {j : ℕ} {h : j < 2 * s - 4} {b : Bool}
    (a : On G s hs v z x) (e : opp G s hs x = ld l j h b 0) :
    On G s hs v z (ld l j h (xor b (decide (j % 2 = (G.cp l).val))) 2) ∧
      (j % 2 = (G.cp l).val →
        On G s hs v z (ld l j h (!(xor b (decide (j % 2 = (G.cp l).val)))) 1)) := by
  by_cases c : j % 2 = (G.cp l).val
  · rw [decide_eq_true c, Bool.xor_true, Bool.not_not]
    have r : On G s hs v z (ld l j h b 1) := by_rot G s hs v z a e (rot_pos G s h _ _ c)
    exact ⟨by_rot G s hs v z r (opp_rung G s hs _ _ _ _) (rot_pos G s h _ _ c), fun _ => r⟩
  · rw [decide_eq_false c, Bool.xor_false]
    exact ⟨by_rot G s hs v z a e (rot_neg G s h _ _ c), fun d => absurd d c⟩

/-- A pass from left to right. -/
lemma pass_right {y : Fin 14 × Fin 3} {l : Fin 2} {b : Bool} (e : G.fopp y = .inr (l, false, b))
    (h : On G s hs v z (.inr y)) :
    ∀ j (hj : j < 2 * s - 4),
      On G s hs v z (ld l j hj (xor b (flipsF (G.cp l).val j)) 0) ∧
      (j % 2 ≠ (G.cp l).val → On G s hs v z (ld l j hj (!(xor b (flipsF (G.cp l).val j))) 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [flipsF_zero]
    exact enter_fwd G s hs v z h (opp_into_left G s hs e)
  | succ j ih =>
    intro hj
    rw [flipsF_succ, ← Bool.xor_assoc]
    exact enter_fwd G s hs v z (ih (by omega)).1 (opp_right G s hs l j hj _)

/-- A pass from right to left. -/
lemma pass_left {y : Fin 14 × Fin 3} {l : Fin 2} {b : Bool} (e : G.fopp y = .inr (l, true, b))
    (h : On G s hs v z (.inr y)) :
    ∀ d j (hj : j < 2 * s - 4), j + d = 2 * s - 4 - 1 →
      On G s hs v z (ld l j hj (xor b (flipsB (2 * s - 4) (G.cp l).val j)) 2) ∧
      (j % 2 = (G.cp l).val →
        On G s hs v z (ld l j hj (!(xor b (flipsB (2 * s - 4) (G.cp l).val j))) 1)) := by
  intro d
  induction d with
  | zero =>
    intro j hj ej
    obtain rfl : j = 2 * s - 4 - 1 := by omega
    rw [flipsB_last _ _ hs]
    exact enter_bwd G s hs v z h (opp_into_right G s hs e)
  | succ d ih =>
    intro j hj ej
    have hj1 : j + 1 < 2 * s - 4 := by omega
    rw [flipsB_succ _ _ _ hj1, ← Bool.xor_assoc]
    exact enter_bwd G s hs v z (ih (j + 1) hj1 (by omega)).1 (opp_left G s hs l j hj1 _)

lemma step (ho : G.odd = decide (s % 2 = 1)) {y : Fin 14 × Fin 3} (h : On G s hs v z (.inr y)) :
    On G s hs v z (.inr (go G y)) := by
  unfold go
  rcases e : G.fopp y with w | ⟨l, side, b⟩
  · exact by_rot G s hs v z h (opp_fix G s hs e) (rot_fix _ _ _)
  · have last : 2 * s - 4 - 1 < 2 * s - 4 := by omega
    cases side
    · have a := (pass_right G s hs v z e h _ last).1
      rw [flipsF_last _ _ hs, odd_eq G s ho] at a
      exact by_rot G s hs v z a (opp_right_end G s hs l _ (by omega) _) (rot_fix _ _ _)
    · have a := (pass_left G s hs v z e h (2 * s - 4 - 1) 0 (by omega) (by omega)).1
      rw [flipsB_zero _ _ hs, odd_eq G s ho] at a
      exact by_rot G s hs v z a (opp_left_end G s hs l _ _) (rot_fix _ _ _)

end

lemma connected (ho : G.odd = decide (s % 2 = 1)) (x : X s) :
    (pi G s hs v).SameCycle (.inr (G.base (col G s x))) x := by
  have fix : ∀ y, On G s hs v (.inr (G.base (G.fcol y))) (.inr y) := by
    intro y
    obtain ⟨k, -, e⟩ := v.walk y
    have : ∀ k, On G s hs v (.inr (G.base (G.fcol y)))
        (.inr ((go G)^[k] (G.base (G.fcol y)))) := by
      intro k
      induction k with
      | zero => exact SameCycle.refl _ _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact step G s hs v _ ho ih
    have := this k
    rwa [e] at this
  have xx : ∀ b o : Bool, xor (xor b o) o = b := by decide
  revert x
  refine cases_dart s fix (fun l j h b k => ?_)
  rw [col_ld]
  -- the passes through this dart are entered from fixed darts of the same circuit
  have fwd : ∀ b0, On G s hs v (.inr (G.base (G.cf l b0))) (ld l j h (xor b0 (flipsF (G.cp l).val j)) 0)
      ∧ (j % 2 ≠ (G.cp l).val →
        On G s hs v (.inr (G.base (G.cf l b0))) (ld l j h (!(xor b0 (flipsF (G.cp l).val j))) 1)) := by
    intro b0
    have f := fix (G.port (l, false, b0))
    rw [v.left] at f
    exact pass_right G s hs v _ (v.outof _) f j h
  have bwd : ∀ b0, On G s hs v (.inr (G.base (G.cb l b0)))
        (ld l j h (xor b0 (flipsB (2 * s - 4) (G.cp l).val j)) 2)
      ∧ (j % 2 = (G.cp l).val → On G s hs v (.inr (G.base (G.cb l b0)))
        (ld l j h (!(xor b0 (flipsB (2 * s - 4) (G.cp l).val j))) 1)) := by
    intro b0
    have f := fix (G.port (l, true, b0))
    rw [v.right] at f
    exact pass_left G s hs v _ (v.outof _) f (2 * s - 4 - 1 - j) j h (by omega)
  have nx : ∀ b o : Bool, (!(xor (xor (!b) o) o)) = b := by decide
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [lcol0]
    have := (fwd (xor b (flipsF (G.cp l).val j))).1
    rwa [xx] at this
  · by_cases c : j % 2 = (G.cp l).val
    · rw [lcol1p G _ _ _ _ c]
      have := (bwd (xor (!b) (flipsB (2 * s - 4) (G.cp l).val j))).2 c
      rwa [nx] at this
    · rw [lcol1n G _ _ _ _ c]
      have := (fwd (xor (!b) (flipsF (G.cp l).val j))).2 c
      rwa [nx] at this
  · rw [lcol2]
    have := (bwd (xor b (flipsB (2 * s - 4) (G.cp l).val j))).1
    rwa [xx] at this

end

/-! ### The genus -/

/-- The conditions on the currents of the two ladders. -/
structure Currents (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) : Prop where
  portl : ∀ l b, (12 * s : ℤ) ∣ G.fa (G.port (l, false, b)) * s + G.fb (G.port (l, false, b))
    + lcur (u l) κ 0 b 2
  portr : ∀ l b, (12 * s : ℤ) ∣ G.fa (G.port (l, true, b)) * s + G.fb (G.port (l, true, b))
    + lcur (u l) κ (2 * s - 4 - 1) b 0
  rail : ∀ l b j, j < 2 * s - 4 →
    ((G.cb l (xor b (flipsB (2 * s - 4) (G.cp l).val (j + 1)))).val : ℤ)
      = ((lcol G (2 * s - 4) l j b 0).val + lcur (u l) κ j b 0) % 2
  rung : ∀ l b j, j < 2 * s - 4 →
    ((lcol G (2 * s - 4) l j (!b) 1).val : ℤ)
      = ((lcol G (2 * s - 4) l j b 1).val + lcur (u l) κ j b 1) % 2

def cur (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (x : X s) : ℤ :=
  match x with
  | .inl (l, j, b, k) => lcur (u l) κ j.val b k
  | .inr y => G.fa y * s + G.fb y

theorem exact (n s : ℕ) (hn : n = 12 * s) (hs : 3 ≤ s) [NeZero n] (v : G.Valid)
    (ho : G.odd = decide (s % 2 = 1)) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (c : Currents G s u κ)
    (surj : ∀ r : Fin 2, ∀ e : ℤ, 2 ≤ e → e ≤ 6 * s →
      ∃ x : X s, col G s x = r ∧ (n : ℤ) ∣ cur G s u κ x - e) :
    genus n = 12 * s ^ 2 - 9 * s + 2 := by
  set cz : X s → ZMod n := fun x => (cur G s u κ x : ZMod n) with hcz
  have zdvd : ∀ w : ℤ, (12 * s : ℤ) ∣ w → (w : ZMod n) = 0 := by
    intro w h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
    exact_mod_cast h
  have sdvd : ∀ a b : ℤ, b = 0 → 12 ∣ a → (12 * s : ℤ) ∣ a * s + b := by
    intro a b hb ha
    rw [hb, add_zero]
    exact mul_dvd_mul_right ha _
  have two : (2 : ℤ) ∣ (12 * s : ℤ) := ⟨6 * s, by ring⟩
  have cur_opp : ∀ x, cz (opp G s hs x) = -cz x := by
    intro x
    suffices (12 * s : ℤ) ∣ cur G s u κ (opp G s hs x) + cur G s u κ x by
      have h := zdvd _ this
      rw [Int.cast_add] at h
      exact eq_neg_of_add_eq_zero_left h
    revert x
    refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
    · rcases e : G.fopp y with z | ⟨l, side, b⟩
      · rw [opp_fix G s hs e]
        change (12 * s : ℤ) ∣ (G.fa z * s + G.fb z) + (G.fa y * s + G.fb y)
        obtain ⟨p, q⟩ := v.join _ _ e
        have := sdvd _ _ p q
        rwa [show (G.fa z * s + G.fb z) + (G.fa y * s + G.fb y)
          = (G.fa y + G.fa z) * s + (G.fb y + G.fb z) by ring]
      · have p := v.into _ _ e
        cases side
        · rw [opp_into_left G s hs e, ← p]
          have := c.portl l b
          rwa [add_comm] at this
        · rw [opp_into_right G s hs e, ← p]
          have := c.portr l b
          rwa [add_comm] at this
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · by_cases d : j + 1 < 2 * s - 4
        · rw [opp_right G s hs l j d]
          have : cur G s u κ (ld l (j + 1) d b 2) + cur G s u κ (ld l j h b 0) = 0 := by
            change lcur (u l) κ (j + 1) b 2 + lcur (u l) κ j b 0 = 0
            cases b <;> simp [lcur, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          rw [this]; exact dvd_zero _
        · rw [opp_right_end G s hs l j (by omega)]
          have := c.portr l b
          rw [show 2 * s - 4 - 1 = j by omega] at this
          exact this
      · rw [opp_rung]
        have : cur G s u κ (ld l j h (!b) 1) + cur G s u κ (ld l j h b 1) = 0 := by
          change lcur (u l) κ j (!b) 1 + lcur (u l) κ j b 1 = 0
          cases b <;> simp [lcur]
        rw [this]; exact dvd_zero _
      · cases j with
        | zero =>
          rw [opp_left_end]
          exact c.portl l b
        | succ j =>
          rw [opp_left]
          have : cur G s u κ (ld l j (by omega) b 0) + cur G s u κ (ld l (j + 1) h b 2) = 0 := by
            change lcur (u l) κ j b 0 + lcur (u l) κ (j + 1) b 2 = 0
            cases b <;> simp [lcur, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          rw [this]; exact dvd_zero _
  have rot3 : ∀ x, rot G s (rot G s (rot G s x)) = x := by
    have a : ∀ k t : Fin 3, k + t + t + t = k := by decide
    refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
    · exact congrArg (fun k => (Sum.inr (y.1, k) : X s)) (a y.2 1)
    · exact congrArg (ld l j h b) (a k _)
  have kir : ∀ x, cz x + cz (rot G s x) + cz (rot G s (rot G s x)) = 0 := by
    intro x
    suffices (12 * s : ℤ) ∣ cur G s u κ x + cur G s u κ (rot G s x)
        + cur G s u κ (rot G s (rot G s x)) by
      have h := zdvd _ this
      rwa [Int.cast_add, Int.cast_add] at h
    revert x
    refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
    · obtain ⟨w, k⟩ := y
      obtain ⟨p, q⟩ := v.vertex w
      have := sdvd _ _ p q
      rw [rot_fix, rot_fix]
      change (12 * s : ℤ) ∣ (G.fa (w, k) * s + G.fb (w, k)) + (G.fa (w, k + 1) * s + G.fb (w, k + 1))
        + (G.fa (w, k + 1 + 1) * s + G.fb (w, k + 1 + 1))
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl <;>
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl] <;>
        · convert this using 1
          ring
    · rw [rot_ld, rot_ld]
      have : cur G s u κ (ld l j h b k) + cur G s u κ (ld l j h b (k + turn G l j))
          + cur G s u κ (ld l j h b (k + turn G l j + turn G l j)) = 0 := by
        change lcur (u l) κ j b k + lcur (u l) κ j b (k + turn G l j)
          + lcur (u l) κ j b (k + turn G l j + turn G l j) = 0
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        have ht : turn G l j = 1 ∨ turn G l j = 2 := by unfold turn; split <;> simp
        rcases hk with rfl | rfl | rfl <;> rcases ht with t | t <;> rw [t] <;> cases b <;>
          simp only [lcur, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
            show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
            show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
            show (2 : Fin 3) + 1 + 1 = 1 from rfl, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            show (0 : Fin 3) ≠ 1 by decide, if_true, if_false, Bool.false_eq_true] <;> ring
      rw [this]; exact dvd_zero _
  -- parities
  have par : ∀ x, ((col G s (opp G s hs x)).val : ℤ) = ((col G s x).val + cur G s u κ x) % 2 := by
    have odd1 : (s : ℤ) % 2 = (if G.odd then 1 else 0) := by
      rw [ho]
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h] <;> omega
    have fx : ∀ y, cur G s u κ (.inr y) % 2
        = (G.fa y * (if G.odd then 1 else 0) + G.fb y) % 2 := by
      intro y
      change (G.fa y * s + G.fb y) % 2 = _
      rw [Int.add_emod, Int.mul_emod, odd1]
      conv_rhs => rw [Int.add_emod, Int.mul_emod]
      cases G.odd <;> simp
    -- the relation is symmetric
    have sym : ∀ x y, opp G s hs x = y →
        ((col G s y).val : ℤ) = ((col G s x).val + cur G s u κ x) % 2 →
        ((col G s x).val : ℤ) = ((col G s y).val + cur G s u κ y) % 2 := by
      intro x y e h
      have a := cur_opp x
      rw [e] at a
      have b : (12 * s : ℤ) ∣ cur G s u κ y + cur G s u κ x := by
        have : ((cur G s u κ y + cur G s u κ x : ℤ) : ZMod n) = 0 := by
          rw [Int.cast_add]
          change cz y + cz x = 0
          rw [a, neg_add_cancel]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn] at this
        exact_mod_cast this
      have := two.trans b
      have := (col G s x).isLt
      have := (col G s y).isLt
      omega
    have xx : ∀ b o : Bool, xor (xor b o) o = b := by decide
    refine cases_dart s (fun y => ?_) (fun l j h b k => ?_)
    · rcases e : G.fopp y with z | ⟨l, side, b⟩
      · rw [opp_fix G s hs e]
        change ((G.fcol z).val : ℤ) = ((G.fcol y).val + cur G s u κ (.inr y)) % 2
        rw [v.parity _ _ e]
        have := fx y
        omega
      · have p := v.into _ _ e
        cases side
        · rw [opp_into_left G s hs e, col_ld, lcol2, flipsB_zero _ _ hs, odd_eq G s ho]
          change _ = ((G.fcol y).val + cur G s u κ (.inr y)) % 2
          have q := v.portparity l b
          have := fx y
          rw [← p, v.left] at *
          omega
        · have last : 2 * s - 4 - 1 < 2 * s - 4 := by omega
          have back : opp G s hs (ld l (2 * s - 4 - 1) last b 0) = .inr y := by
            rw [opp_right_end G s hs l _ (by omega), p]
          rw [opp_into_right G s hs e]
          refine sym _ _ back ?_
          have q := c.rail l b _ last
          rw [show 2 * s - 4 - 1 + 1 = 2 * s - 4 by omega, flipsB_end _ _ (by omega),
            Bool.xor_false] at q
          change ((G.fcol y).val : ℤ) = _
          rw [← p, v.right]
          exact q
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      have rl : ∀ j (h : j < 2 * s - 4),
          ((col G s (opp G s hs (ld l j h b 0))).val : ℤ)
            = ((col G s (ld l j h b 0)).val + cur G s u κ (ld l j h b 0)) % 2 := by
        intro j h
        by_cases d : j + 1 < 2 * s - 4
        · rw [opp_right G s hs l j d, col_ld, lcol2]
          exact c.rail l b j h
        · rw [opp_right_end G s hs l j (by omega)]
          change ((G.fcol _).val : ℤ) = _
          have q := c.rail l b j h
          rw [show j + 1 = 2 * s - 4 by omega, flipsB_end _ _ (by omega), Bool.xor_false] at q
          rw [v.right]
          exact q
      rcases hk with rfl | rfl | rfl
      · exact rl j h
      · rw [opp_rung]
        exact c.rung l b j h
      · cases j with
        | zero =>
          rw [opp_left_end]
          have back : opp G s hs (.inr (G.port (l, false, b))) = ld l 0 h b 2 :=
            opp_into_left G s hs (v.outof _)
          refine sym _ _ back ?_
          rw [col_ld, lcol2, flipsB_zero _ _ hs, odd_eq G s ho]
          change _ = ((G.fcol (G.port (l, false, b))).val + cur G s u κ (.inr _)) % 2
          have q := v.portparity l b
          have := fx (G.port (l, false, b))
          rw [v.left]
          omega
        | succ j =>
          have back := opp_right G s hs l j h b
          rw [opp_left]
          refine sym _ _ back ?_
          have := rl j (by omega)
          rwa [back] at this
  have colpar : ∀ x, (col G s (opp G s hs x)).val = ((col G s x).val + (cz x).val) % 2 := by
    intro x
    have h := par x
    have : (((cz x).val % 2 : ℕ) : ℤ) = cur G s u κ x % 2 := by
      rw [Int.natCast_mod, hcz, ZMod.val_intCast]
      exact Int.emod_emod_of_dvd _ (by rw [hn]; exact_mod_cast two)
    omega
  have surj' : ∀ r, ∀ d : ZMod n, d ≠ 0 → d ≠ 1 → d ≠ -1 → ∃ x, col G s x = r ∧ cz x = d := by
    intro r d d0 d1 dm
    have hv : ((d.val : ℕ) : ZMod n) = d := ZMod.natCast_zmod_val d
    have hlt : d.val < n := ZMod.val_lt d
    have v0 : d.val ≠ 0 := fun e => d0 (by rw [← hv, e, Nat.cast_zero])
    have v1 : d.val ≠ 1 := fun e => d1 (by rw [← hv, e, Nat.cast_one])
    have vm : d.val ≠ n - 1 := fun e => dm (by
      rw [← hv, e, Nat.cast_sub (by omega), ZMod.natCast_self]; simp)
    have get : ∀ r (e : ℤ), 2 ≤ e → e ≤ 6 * s → ∃ x, col G s x = r ∧ cz x = (e : ZMod n) := by
      intro r e a b
      obtain ⟨x, p, q⟩ := surj r e a b
      refine ⟨x, p, ?_⟩
      have : ((cur G s u κ x - e : ℤ) : ZMod n) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 q
      rwa [Int.cast_sub, sub_eq_zero] at this
    by_cases h : d.val ≤ 6 * s
    · obtain ⟨x, p, q⟩ := get r d.val (by omega) (by omega)
      exact ⟨x, p, by rw [q, Int.cast_natCast, hv]⟩
    · set e : ℕ := n - d.val with he
      obtain ⟨x, p, q⟩ := get ⟨(r.val + e) % 2, Nat.mod_lt _ (by norm_num)⟩ e (by omega) (by omega)
      have de : -(((e : ℕ) : ℤ) : ZMod n) = d := by
        rw [Int.cast_natCast, he, Nat.cast_sub hlt.le, ZMod.natCast_self, hv]; ring
      refine ⟨opp G s hs x, ?_, by rw [cur_opp, q, de]⟩
      apply Fin.ext
      rw [colpar, p, q, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : e < n)]
      have := r.isLt
      change ((r.val + e) % 2 + e) % 2 = r.val
      omega
  have card : Fintype.card (X s) = 2 * (n - 3) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have sq : 9 * s ≤ 12 * s ^ 2 := by nlinarith
  have := exact_of_current_graph n 2 (by omega) (by omega) (oppP G s hs v) (rot G s) cz (col G s)
    (opp_opp G s hs v) rot3 cur_opp kir (col_next G s hs v ho)
    (fun x => Fin.ext (by
      refine (colpar x).trans ?_
      simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]))
    surj' card (fun x y e => by
      have a := connected G s hs v ho x
      have b := connected G s hs v ho y
      rw [e] at a
      exact a.symm.trans b)
    (12 * s ^ 2 - 9 * s + 1) (by subst n; push_cast [Nat.cast_sub sq]; ring)
  omega

end Ladder

end A393289

-- ===== Sun

/-!
# Sun's current graphs for `K_{12s} - C_{12s}` (arXiv:1911.05214, Figures 15 and 16), `s ≥ 3`

For each parity of `s`: the finite data on the fourteen vertices outside the ladders, the currents
on the ladders, and for every difference `2 ≤ e ≤ 6 s` two darts of different circuits carrying it.
-/

namespace A393289.Sun

open Equiv OMA.S_oeis_a393289 A393289.Ladder

abbrev fx (v : Fin 14) (k : Fin 3) : (Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool) := .inl (v, k)
abbrev ln (l : Fin 2) (side b : Bool) : (Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool) := .inr (l, side, b)

/-- Where the edge of a dart leads, its circuit, and its current `a s + b` as `a`, `b`. -/
abbrev Entry := ((Fin 14 × Fin 3) ⊕ (Fin 2 × Bool × Bool)) × Fin 2 × ℤ × ℤ

/-- Two darts of different circuits with current `e` serve both circuits. -/
lemma of_pair (G : Fig) (s n : ℕ) (u : Fin 2 → ℕ → ℤ) (κ e : ℤ) (x y : X s)
    (hx : (n : ℤ) ∣ cur G s u κ x - e) (hy : (n : ℤ) ∣ cur G s u κ y - e)
    (ne : col G s x ≠ col G s y) :
    ∀ r : Fin 2, ∃ z : X s, col G s z = r ∧ (n : ℤ) ∣ cur G s u κ z - e := by
  intro r
  have : col G s x = r ∨ col G s y = r := by omega
  rcases this with h | h
  exacts [⟨x, h, hx⟩, ⟨y, h, hy⟩]

lemma cur_fix (G : Fig) (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (v : Fin 14) (k : Fin 3) :
    cur G s u κ (.inr (v, k)) = G.fa (v, k) * s + G.fb (v, k) := rfl

lemma cur_lad (G : Fig) (s : ℕ) (u : Fin 2 → ℕ → ℤ) (κ : ℤ) (l : Fin 2) (j : ℕ)
    (h : j < 2 * s - 4) (b : Bool) (k : Fin 3) :
    cur G s u κ (ld l j h b k) = lcur (u l) κ j b k := rfl

lemma col_fix (G : Fig) (s : ℕ) (y : Fin 14 × Fin 3) : col G s (.inr y) = G.fcol y := rfl

/-! ## The two figures -/

/-! `s` even -/

/-- Figure 15. One row for each vertex: `(other end, circuit, a, b)` for each of its three
darts. The comments give the vertex names used in `search/sun.py`. -/
def tab0 : Fin 14 → Fin 3 → Entry :=
  ![![(ln 0 false false, 0, -3, 2), (fx 0 1, 0, -6, 0), (fx 1 0, 0, -3, -2)],  -- T0
    ![(fx 0 2, 0, 3, 2), (fx 6 1, 0, 6, -1), (ln 0 false true, 1, 3, -1)],  -- B0
    ![(fx 12 0, 0, -6, 2), (ln 0 true false, 0, 0, 4), (fx 4 0, 0, 6, -6)],  -- J
    ![(fx 4 1, 1, 0, 3), (fx 5 2, 0, 0, 2), (ln 0 true true, 0, 0, -5)],  -- S1
    ![(fx 2 2, 0, -6, 6), (fx 3 0, 0, 0, -3), (fx 5 0, 1, 6, -3)],  -- M
    ![(fx 4 2, 0, -6, 3), (fx 9 0, 1, 6, -1), (fx 3 1, 0, 0, -2)],  -- S2
    ![(fx 8 1, 1, 0, 2), (fx 1 1, 1, -6, 1), (fx 7 2, 0, 6, -3)],  -- L1a
    ![(fx 8 2, 0, 0, 3), (fx 10 0, 1, 6, -6), (fx 6 2, 1, -6, 3)],  -- N
    ![(ln 1 false false, 0, 0, 5), (fx 6 0, 1, 0, -2), (fx 7 0, 1, 0, -3)],  -- L2a
    ![(fx 5 1, 0, -6, 1), (fx 11 0, 1, -3, -2), (ln 1 true false, 1, -3, 1)],  -- R1
    ![(fx 7 1, 1, -6, 6), (ln 1 false true, 1, 0, -4), (fx 13 1, 1, 6, -2)],  -- Qa
    ![(fx 9 1, 1, 3, 2), (fx 11 1, 1, -6, 0), (ln 1 true true, 1, 3, -2)],  -- R0
    ![(fx 2 0, 0, 6, -2), (fx 13 2, 0, 3, 1), (fx 13 0, 1, 3, 1)],  -- U
    ![(fx 12 2, 0, -3, -1), (fx 10 2, 1, -6, 2), (fx 12 1, 1, -3, -1)]]  -- D

def fopp0 (v : Fin 14) (k : Fin 3) := (tab0 v k).1
def fcol0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.1
def fa0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.2.1
def fb0 (v : Fin 14) (k : Fin 3) := (tab0 v k).2.2.2

def port0 : Fin 2 → Fin 2 → Fin 2 → Fin 14 × Fin 3 :=
  ![![![(0, 0), (1, 2)], ![(2, 1), (3, 2)]], ![![(8, 0), (10, 1)], ![(9, 2), (11, 2)]]]

def G0 : Fig where
  cp := ![0, 1]
  fopp x := fopp0 x.1 x.2
  port p := port0 p.1 (cond p.2.1 1 0) (cond p.2.2 1 0)
  cf l b := cond b 1 0
  cb l b := l
  fcol x := fcol0 x.1 x.2
  fa x := fa0 x.1 x.2
  fb x := fb0 x.1 x.2
  odd := false
  base := ![(0, 0), (1, 2)]

lemma valid0 : G0.Valid := by 
  constructor <;> decide +kernel

def u0 (s : ℕ) (l : Fin 2) (j : ℕ) : ℤ :=
  if l = 0 then
    if j % 2 = 0 then -(3 * (s : ℤ) - 2 - 3 * ((j / 2 : ℕ) : ℤ)) else -(3 * (s : ℤ) + 4 + 3 * ((j / 2 : ℕ) : ℤ))
  else
    if j % 2 = 0 then 5 + 3 * ((j / 2 : ℕ) : ℤ) else 6 * (s : ℤ) - 4 - 3 * ((j / 2 : ℕ) : ℤ)

abbrev κ0 (s : ℕ) : ℤ := 1

/-! `s` odd -/

/-- Figure 16. One row for each vertex: `(other end, circuit, a, b)` for each of its three
darts. The comments give the vertex names used in `search/sun.py`. -/
def tab1 : Fin 14 → Fin 3 → Entry :=
  ![![(ln 0 false false, 0, -6, 2), (fx 1 0, 0, 0, -2), (fx 0 2, 0, -6, 0)],  -- A0
    ![(fx 0 1, 0, 0, 2), (ln 0 false true, 0, 0, -5), (fx 8 0, 1, 0, 3)],  -- C0
    ![(ln 1 false false, 1, -3, -4), (fx 10 0, 0, 3, -2), (fx 3 0, 1, 0, 6)],  -- H0
    ![(fx 2 2, 1, 0, -6), (ln 1 false true, 1, -3, 1), (fx 10 2, 1, 3, 5)],  -- I0
    ![(fx 11 0, 0, -3, 2), (ln 0 true false, 1, 3, 4), (fx 5 0, 0, 0, -6)],  -- Ae
    ![(fx 4 2, 0, 0, 6), (fx 8 2, 0, -3, -5), (ln 0 true true, 0, 3, -1)],  -- Ce
    ![(fx 6 0, 1, -6, 0), (fx 7 0, 1, 0, 2), (ln 1 true false, 1, 6, -2)],  -- He
    ![(fx 6 1, 1, 0, -2), (fx 11 1, 1, 0, -3), (ln 1 true true, 0, 0, 5)],  -- Ie
    ![(fx 1 2, 0, 0, -3), (fx 9 0, 1, -3, -2), (fx 5 1, 0, 3, 5)],  -- E1
    ![(fx 8 1, 0, 3, 2), (fx 10 1, 1, 6, -3), (fx 12 2, 0, 3, 1)],  -- E2
    ![(fx 2 1, 1, -3, 2), (fx 9 1, 0, -6, 3), (fx 3 2, 1, -3, -5)],  -- F
    ![(fx 4 0, 1, 3, -2), (fx 7 1, 0, 0, 3), (fx 13 0, 1, -3, -1)],  -- W
    ![(fx 13 1, 0, -3, -2), (fx 13 2, 1, -6, 3), (fx 9 2, 0, -3, -1)],  -- G
    ![(fx 11 2, 1, 3, 1), (fx 12 0, 1, 3, 2), (fx 12 1, 0, 6, -3)]]  -- G2

def fopp1 (v : Fin 14) (k : Fin 3) := (tab1 v k).1
def fcol1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.1
def fa1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.2.1
def fb1 (v : Fin 14) (k : Fin 3) := (tab1 v k).2.2.2

def port1 : Fin 2 → Fin 2 → Fin 2 → Fin 14 × Fin 3 :=
  ![![![(0, 0), (1, 1)], ![(4, 1), (5, 2)]], ![![(2, 0), (3, 1)], ![(6, 2), (7, 2)]]]

def G1 : Fig where
  cp := ![1, 0]
  fopp x := fopp1 x.1 x.2
  port p := port1 p.1 (cond p.2.1 1 0) (cond p.2.2 1 0)
  cf l b := l
  cb l b := cond b 0 1
  fcol x := fcol1 x.1 x.2
  fa x := fa1 x.1 x.2
  fb x := fb1 x.1 x.2
  odd := true
  base := ![(0, 0), (1, 2)]

lemma valid1 : G1.Valid := by 
  constructor <;> decide +kernel

def u1 (s : ℕ) (l : Fin 2) (j : ℕ) : ℤ :=
  if l = 0 then
    if j % 2 = 0 then -(6 * (s : ℤ) - 2 - 3 * ((j / 2 : ℕ) : ℤ)) else -(4 + 3 * ((j / 2 : ℕ) : ℤ))
  else
    if j % 2 = 0 then -(3 * (s : ℤ) + 4 + 3 * ((j / 2 : ℕ) : ℤ)) else -(3 * (s : ℤ) - 5 - 3 * ((j / 2 : ℕ) : ℤ))

abbrev κ1 (s : ℕ) : ℤ := (-6 * (s : ℤ) - 3)

/-! ## Tactics shared by the two figures -/

/-! ## `s` even -/

lemma currents0 (s : ℕ) (hs : 3 ≤ s) (par : s % 2 = 0) : Currents G0 s (u0 s) (κ0 s) := by
  constructor
  case portl =>
    intro l b
    fin_cases l <;> cases b <;> (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case portr =>
    intro l b
    have a : (2 * s - 4 - 1) % 2 = 1 := by omega
    have c : (2 * s - 4 - 1 + 1) % 2 = 0 := by omega
    fin_cases l <;> cases b <;> (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, a, c]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case rail =>
    intro l b j hj
    have o : decide (s % 2 = 1) = (G0).odd := by rw [par]; rfl
    rw [lcol_mod G0 s hs l j (by omega), flipsB_mod _ _ _ hs (by omega), o]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have h' : (j + 1) % 4 = 1 := by omega); (have h' : (j + 1) % 4 = 2 := by omega);
       (have h' : (j + 1) % 4 = 3 := by omega); (have h' : (j + 1) % 4 = 0 := by omega)] <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h, h'] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega
  case rung =>
    intro l b j hj
    have o : decide (s % 2 = 1) = (G0).odd := by rw [par]; rfl
    rw [lcol_mod G0 s hs l j (by omega), lcol_mod G0 s hs l j (by omega), o]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega

set_option maxHeartbeats 3000000 in
theorem exact0 (s : ℕ) (hs : 3 ≤ s) (par : s % 2 = 0) :
    genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  have : NeZero (12 * s) := ⟨by omega⟩
  have o : decide (s % 2 = 1) = G0.odd := by rw [par]; rfl
  refine Ladder.exact G0 (12 * s) s rfl hs valid0 o.symm (u0 s) (κ0 s) (currents0 s hs par) ?_
  intro r e lo hi
  revert r
  by_cases c0 : (e - (6)) % 3 = 0 ∧ 6 ≤ e ∧ e ≤ 6 * (s : ℤ) - 9
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 6 + 3 * (i : ℤ) :=
      ⟨((e - (6)) / 3).toNat, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i with ip | ip
    · refine of_pair _ _ _ _ _ _ (ld 0 i (by omega) false 1) (ld 1 (2 * s - 5 - i) (by omega) false 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ i (by omega),
          lcol_mod _ _ (by assumption) _ (2 * s - 5 - i) (by omega), ‹decide (_ % 2 = 1) = _›]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
    · refine of_pair _ _ _ _ _ _ (ld 0 i (by omega) true 1) (ld 1 (2 * s - 5 - i) (by omega) true 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ i (by omega),
          lcol_mod _ _ (by assumption) _ (2 * s - 5 - i) (by omega), ‹decide (_ % 2 = 1) = _›]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
  by_cases c1 : (e - (4)) % 3 = 0 ∧ 7 ≤ e ∧ e ≤ 3 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 4 + 3 * (i : ℤ) :=
      ⟨((e - (4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * (s - 2 - i)) (by omega) false 2) (ld 1 (2 * i) (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * (s - 2 - i)) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * (s - 2 - i)) % 4 = 0 ∨ (2 * (s - 2 - i)) % 4 = 1 ∨ (2 * (s - 2 - i)) % 4 = 2 ∨ (2 * (s - 2 - i)) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c2 : (e - (3 * (s : ℤ) + 4)) % 3 = 0 ∧ 3 * (s : ℤ) + 4 ≤ e ∧ e ≤ 6 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 4 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i + 1) (by omega) false 2) (ld 1 (2 * s - 5 - 2 * i) (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * i + 1) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * s - 5 - 2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c3 : (e - (5)) % 3 = 0 ∧ 8 ≤ e ∧ e ≤ 3 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 5 + 3 * (i : ℤ) :=
      ⟨((e - (5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * s - 5 - 2 * i) (by omega) true 0) (ld 1 (2 * i - 1) (by omega) false 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * s - 5 - 2 * i) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * i - 1) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i - 1) % 4 = 0 ∨ (2 * i - 1) % 4 = 1 ∨ (2 * i - 1) % 4 = 2 ∨ (2 * i - 1) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c4 : (e - (3 * (s : ℤ) + 5)) % 3 = 0 ∧ 3 * (s : ℤ) + 5 ≤ e ∧ e ≤ 6 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 5 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i) (by omega) true 0) (ld 1 (2 * s - 6 - 2 * i) (by omega) false 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * i) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * s - 6 - 2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 6 - 2 * i) % 4 = 0 ∨ (2 * s - 6 - 2 * i) % 4 = 1 ∨ (2 * s - 6 - 2 * i) % 4 = 2 ∨ (2 * s - 6 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  have special : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 3 * (s : ℤ) - 2 ∨ e = 3 * (s : ℤ) - 1 ∨ e = 3 * (s : ℤ) + 1 ∨ e = 3 * (s : ℤ) + 2 ∨ e = 6 * (s : ℤ) - 6 ∨ e = 6 * (s : ℤ) - 3 ∨ e = 6 * (s : ℤ) - 2 ∨ e = 6 * (s : ℤ) - 1 ∨ e = 6 * (s : ℤ) := by
    omega
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine of_pair _ _ _ _ _ _ (.inr (3, 1)) (.inr (6, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (7, 0)) (.inr (3, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 1)) (ld 1 0 (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (8, 0)) (ld 0 (2 * s - 5) (by omega) true 0) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ (2 * s - 5) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * s - 5) % 4 = 0 ∨ (2 * s - 5) % 4 = 1 ∨ (2 * s - 5) % 4 = 2 ∨ (2 * s - 5) % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (ld 0 0 (by omega) false 2) (.inr (11, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (ld 1 (2 * s - 5) (by omega) false 0) (.inr (1, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ (2 * s - 5) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * s - 5) % 4 = 0 ∨ (2 * s - 5) % 4 = 1 ∨ (2 * s - 5) % 4 = 2 ∨ (2 * s - 5) % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (12, 1)) (.inr (12, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (1, 0)) (.inr (11, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 2)) (.inr (7, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (6, 2)) (.inr (4, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (12, 0)) (.inr (10, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (1, 1)) (.inr (5, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (0, 1)) (.inr (11, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide

/-! ## `s` odd -/

lemma currents1 (s : ℕ) (hs : 3 ≤ s) (par : s % 2 = 1) : Currents G1 s (u1 s) (κ1 s) := by
  constructor
  case portl =>
    intro l b
    fin_cases l <;> cases b <;> (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case portr =>
    intro l b
    have a : (2 * s - 4 - 1) % 2 = 1 := by omega
    have c : (2 * s - 4 - 1 + 1) % 2 = 0 := by omega
    fin_cases l <;> cases b <;> (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, a, c]) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
  case rail =>
    intro l b j hj
    have o : decide (s % 2 = 1) = (G1).odd := by rw [par]; rfl
    rw [lcol_mod G1 s hs l j (by omega), flipsB_mod _ _ _ hs (by omega), o]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have h' : (j + 1) % 4 = 1 := by omega); (have h' : (j + 1) % 4 = 2 := by omega);
       (have h' : (j + 1) % 4 = 3 := by omega); (have h' : (j + 1) % 4 = 0 := by omega)] <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h, h'] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega
  case rung =>
    intro l b j hj
    have o : decide (s % 2 = 1) = (G1).odd := by rw [par]; rfl
    rw [lcol_mod G1 s hs l j (by omega), lcol_mod G1 s hs l j (by omega), o]
    rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with h | h | h | h <;>
      [(have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega);
       (have p : j % 2 = 0 ∧ (j + 1) % 2 = 1 := by omega);
       (have p : j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega)] <;>
      rw [h] <;> fin_cases l <;> cases b <;>
      (simp [lcolM, lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1, p.1, p.2]) <;> omega

set_option maxHeartbeats 3000000 in
theorem exact1 (s : ℕ) (hs : 3 ≤ s) (par : s % 2 = 1) :
    genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  have : NeZero (12 * s) := ⟨by omega⟩
  have o : decide (s % 2 = 1) = G1.odd := by rw [par]; rfl
  refine Ladder.exact G1 (12 * s) s rfl hs valid1 o.symm (u1 s) (κ1 s) (currents1 s hs par) ?_
  intro r e lo hi
  revert r
  by_cases c0 : (e - (9)) % 3 = 0 ∧ 9 ≤ e ∧ e ≤ 6 * (s : ℤ) - 6
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 9 + 3 * (i : ℤ) :=
      ⟨((e - (9)) / 3).toNat, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i with ip | ip
    · refine of_pair _ _ _ _ _ _ (ld 1 i (by omega) true 1) (ld 0 (2 * s - 5 - i) (by omega) false 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ i (by omega),
          lcol_mod _ _ (by assumption) _ (2 * s - 5 - i) (by omega), ‹decide (_ % 2 = 1) = _›]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
    · refine of_pair _ _ _ _ _ _ (ld 1 i (by omega) false 1) (ld 0 (2 * s - 5 - i) (by omega) true 1) ?_ ?_ ?_
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · (first | rw [cur_fix] | rw [cur_lad])
        (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
      · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ i (by omega),
          lcol_mod _ _ (by assumption) _ (2 * s - 5 - i) (by omega), ‹decide (_ % 2 = 1) = _›]
        rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
          rcases (show (2 * s - 5 - i) % 4 = 0 ∨ (2 * s - 5 - i) % 4 = 1 ∨ (2 * s - 5 - i) % 4 = 2 ∨ (2 * s - 5 - i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
          first
            | omega
            | (rw [h, h']; decide)
  by_cases c1 : (e - (4)) % 3 = 0 ∧ 4 ≤ e ∧ e ≤ 3 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 4 + 3 * (i : ℤ) :=
      ⟨((e - (4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i + 1) (by omega) false 2) (ld 1 (2 * s - 5 - 2 * i) (by omega) false 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * i + 1) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * s - 5 - 2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c2 : (e - (3 * (s : ℤ) + 4)) % 3 = 0 ∧ 3 * (s : ℤ) + 7 ≤ e ∧ e ≤ 6 * (s : ℤ) - 5
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 4 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 4)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * (s - 2 - i)) (by omega) false 2) (ld 1 (2 * i) (by omega) false 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * (s - 2 - i)) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * (s - 2 - i)) % 4 = 0 ∨ (2 * (s - 2 - i)) % 4 = 1 ∨ (2 * (s - 2 - i)) % 4 = 2 ∨ (2 * (s - 2 - i)) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c3 : (e - (5)) % 3 = 0 ∧ 8 ≤ e ∧ e ≤ 3 * (s : ℤ) - 4
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 5 + 3 * (i : ℤ) :=
      ⟨((e - (5)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * i) (by omega) true 2) (ld 1 (2 * s - 4 - 2 * i) (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * i) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * s - 4 - 2 * i) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * i) % 4 = 0 ∨ (2 * i) % 4 = 1 ∨ (2 * i) % 4 = 2 ∨ (2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * s - 4 - 2 * i) % 4 = 0 ∨ (2 * s - 4 - 2 * i) % 4 = 1 ∨ (2 * s - 4 - 2 * i) % 4 = 2 ∨ (2 * s - 4 - 2 * i) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  by_cases c4 : (e - (3 * (s : ℤ) + 8)) % 3 = 0 ∧ 3 * (s : ℤ) + 8 ≤ e ∧ e ≤ 6 * (s : ℤ) - 1
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = 3 * (s : ℤ) + 8 + 3 * (i : ℤ) :=
      ⟨((e - (3 * (s : ℤ) + 8)) / 3).toNat, by omega⟩
    refine of_pair _ _ _ _ _ _ (ld 0 (2 * s - 5 - 2 * i) (by omega) true 2) (ld 1 (2 * i + 1) (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_ld, col_ld, lcol_mod _ _ (by assumption) _ (2 * s - 5 - 2 * i) (by omega),
        lcol_mod _ _ (by assumption) _ (2 * i + 1) (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show (2 * s - 5 - 2 * i) % 4 = 0 ∨ (2 * s - 5 - 2 * i) % 4 = 1 ∨ (2 * s - 5 - 2 * i) % 4 = 2 ∨ (2 * s - 5 - 2 * i) % 4 = 3 by omega) with h | h | h | h <;>
        rcases (show (2 * i + 1) % 4 = 0 ∨ (2 * i + 1) % 4 = 1 ∨ (2 * i + 1) % 4 = 2 ∨ (2 * i + 1) % 4 = 3 by omega) with h' | h' | h' | h' <;>
        first
          | omega
          | (rw [h, h']; decide)
  have special : e = 2 ∨ e = 3 ∨ e = 5 ∨ e = 6 ∨ e = 3 * (s : ℤ) - 2 ∨ e = 3 * (s : ℤ) - 1 ∨ e = 3 * (s : ℤ) + 1 ∨ e = 3 * (s : ℤ) + 2 ∨ e = 3 * (s : ℤ) + 4 ∨ e = 3 * (s : ℤ) + 5 ∨ e = 6 * (s : ℤ) - 3 ∨ e = 6 * (s : ℤ) - 2 ∨ e = 6 * (s : ℤ) := by
    omega
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine of_pair _ _ _ _ _ _ (.inr (1, 0)) (.inr (6, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (11, 1)) (.inr (1, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (7, 2)) (ld 0 0 (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (5, 0)) (.inr (2, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (2, 1)) (.inr (11, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (5, 2)) (ld 1 0 (by omega) true 2) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (9, 2)) (.inr (13, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (9, 0)) (.inr (13, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (ld 1 0 (by omega) false 2) (.inr (4, 1)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (8, 2)) (.inr (3, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (.inr (9, 1)) (.inr (13, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide
  · refine of_pair _ _ _ _ _ _ (ld 0 0 (by omega) false 2) (.inr (6, 2)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · simp only [col_fix]
      rw [col_ld, lcol_mod _ _ (by assumption) _ 0 (by omega), ‹decide (_ % 2 = 1) = _›]
      rcases (show 0 % 4 = 0 ∨ 0 % 4 = 1 ∨ 0 % 4 = 2 ∨ 0 % 4 = 3 by omega) with h | h | h | h <;>
        first
          | omega
          | (rw [h]; decide)
  · refine of_pair _ _ _ _ _ _ (.inr (0, 2)) (.inr (6, 0)) ?_ ?_ ?_
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · (first | rw [cur_fix] | rw [cur_lad])
      (simp [lcur, G0, G1, port0, port1, tab0, tab1, fa0, fa1, fb0, fb1, u0, u1, κ0, κ1]) <;> (try split_ifs) <;> (first | exact ⟨0, by push_cast; omega⟩ | exact ⟨1, by push_cast; omega⟩ | exact ⟨-1, by push_cast; omega⟩)
    · rw [col_fix, col_fix]
      decide

/-- Both parities, `s ≥ 3`. -/
theorem exact (s : ℕ) (hs : 3 ≤ s) : genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  exacts [exact0 s hs h, exact1 s hs h]

end A393289.Sun

-- ===== All

/-! The genus of the complement of the path P_n for n ≡ 0, 9 (mod 12). -/

namespace A393289

open OMA.S_oeis_a393289

theorem genus_twelve_mul (s : ℕ) (hs : 1 ≤ s) : genus (12 * s) = 12 * s ^ 2 - 9 * s + 2 := by
  by_cases a : s = 1
  · subst a
    simpa using small12
  by_cases b : s = 2
  · subst b
    simpa using small24
  exact Sun.exact s (by omega)

/-- The same statement in the form used by the conjecture. -/
theorem conjecture_of_twelve_dvd (n : ℕ) (hn : 12 ≤ n) (d : 12 ∣ n) :
    (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  obtain ⟨s, rfl⟩ := d
  have hs : 1 ≤ s := by omega
  have a : 9 * s ≤ 12 * s ^ 2 := by nlinarith
  rw [if_neg (by omega), genus_twelve_mul s hs]
  symm
  rw [Int.ceil_eq_iff]
  push_cast [Nat.cast_sub a]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; ring_nf; linarith
  · rw [div_le_iff₀ (by norm_num)]; ring_nf; linarith

end A393289

theorem OMA.solution : OMA.R_oeis_a393289_R1.H2 := by
  intro n hn h
  have e := A393289.conjecture_of_twelve_dvd n (by omega) (Nat.dvd_of_mod_eq_zero h)
  rw [if_neg (by omega)] at e
  exact e.le
