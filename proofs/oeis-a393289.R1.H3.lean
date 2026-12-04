import OMAReductions.R_oeis_a393289_R1

-- Step H3 of oeis-a393289.R1: the upper bound for n = 9 (mod 12).
-- Credit: @L-sky
-- n = 9 is an explicit rotation system. For n = 12 s + 9 with s >= 1, a current graph with one
-- circuit (Gross and Alpert 1973) gives a triangulation of K_n - C_n, and one handle adds the
-- missing edge of the path complement.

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

-- ===== Nine

/-!
# The path complement for n = 12 s + 9

An index-one current graph (Gross–Alpert 1973 describe the method): a ladder with `2 s + 1` rungs
carrying multiples of three, all currents satisfying Kirchhoff's law in `ℤ`. The explicit currents
below give a triangular embedding of `K_n - C_n`, and the handle step finishes.
-/

namespace A393289.Nine

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-! ## The abstract ladder -/

/-- A dart: column, side (`false` = top, `true` = bottom), position in the vertex. -/
abbrev D (s : ℕ) := Fin (2 * s + 1) × Bool × Fin 3

/-- The ladder closes with a twist when `s` is even. -/
def tw (s : ℕ) : Bool := decide (s % 2 = 0)

def d (s i : ℕ) (b : Bool) (k : Fin 3) : D s := (⟨i % (2 * s + 1), Nat.mod_lt _ (by omega)⟩, b, k)

/-- The other end of the edge. -/
def opp (s : ℕ) (x : D s) : D s :=
  if x.2.2 = 2 then (x.1, !x.2.1, 2)
  else if x.2.2 = 0 then
    if x.1.val = 0 then d s (2 * s) (xor x.2.1 (tw s)) 1 else d s (x.1.val - 1) x.2.1 1
  else
    if x.1.val = 2 * s then d s 0 (xor x.2.1 (tw s)) 0 else d s (x.1.val + 1) x.2.1 0

/-- Vertices rotated backwards: the last top vertex and the odd bottom vertices. -/
def flip (s i : ℕ) (b : Bool) : Bool := if b then decide (i % 2 = 1) else decide (i = 2 * s)

def turn (s : ℕ) (x : D s) : Fin 3 := if flip s x.1.val x.2.1 then 2 else 1

def rot (s : ℕ) : Perm (D s) where
  toFun x := (x.1, x.2.1, x.2.2 + turn s x)
  invFun x := (x.1, x.2.1, x.2.2 - turn s x)
  left_inv x := by
    obtain ⟨i, b, k⟩ := x
    exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv x := by
    obtain ⟨i, b, k⟩ := x
    exact Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))

lemma d_val (s i : ℕ) (b : Bool) (k : Fin 3) (h : i < 2 * s + 1) : (d s i b k).1.val = i :=
  Nat.mod_eq_of_lt h

lemma d_self (s : ℕ) (x : D s) : d s x.1.val x.2.1 x.2.2 = x := by
  obtain ⟨i, b, k⟩ := x
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.isLt)) rfl

lemma opp_two (s i : ℕ) (b : Bool) : opp s (d s i b 2) = d s i (!b) 2 := by
  unfold opp; rw [if_pos (show (d s i b 2).2.2 = 2 from rfl)]; rfl

lemma opp_zero_zero (s : ℕ) (b : Bool) : opp s (d s 0 b 0) = d s (2 * s) (xor b (tw s)) 1 := by
  unfold opp
  rw [if_neg (show (d s 0 b 0).2.2 ≠ 2 from (by decide : (0 : Fin 3) ≠ 2)),
    if_pos (show (d s 0 b 0).2.2 = 0 from rfl), if_pos (d_val s 0 b 0 (by omega))]
  rfl

lemma opp_zero (s i : ℕ) (b : Bool) (h0 : 0 < i) (h : i < 2 * s + 1) :
    opp s (d s i b 0) = d s (i - 1) b 1 := by
  unfold opp
  rw [if_neg (show (d s i b 0).2.2 ≠ 2 from (by decide : (0 : Fin 3) ≠ 2)),
    if_pos (show (d s i b 0).2.2 = 0 from rfl), if_neg (by rw [d_val s i b 0 h]; omega),
    d_val s i b 0 h]
  rfl

lemma opp_one_last (s : ℕ) (b : Bool) : opp s (d s (2 * s) b 1) = d s 0 (xor b (tw s)) 0 := by
  unfold opp
  rw [if_neg (show (d s (2 * s) b 1).2.2 ≠ 2 from (by decide : (1 : Fin 3) ≠ 2)),
    if_neg (show (d s (2 * s) b 1).2.2 ≠ 0 from (by decide : (1 : Fin 3) ≠ 0)),
    if_pos (d_val s (2 * s) b 1 (by omega))]
  rfl

lemma opp_one (s i : ℕ) (b : Bool) (h : i < 2 * s) : opp s (d s i b 1) = d s (i + 1) b 0 := by
  unfold opp
  rw [if_neg (show (d s i b 1).2.2 ≠ 2 from (by decide : (1 : Fin 3) ≠ 2)),
    if_neg (show (d s i b 1).2.2 ≠ 0 from (by decide : (1 : Fin 3) ≠ 0)),
    if_neg (by rw [d_val s i b 1 (by omega)]; omega), d_val s i b 1 (by omega)]
  rfl

lemma opp_opp (s : ℕ) (x : D s) : opp s (opp s x) = x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change opp s (opp s (d s i b k)) = d s i b k
  have xx : xor (xor b (tw s)) (tw s) = b := by cases b <;> cases tw s <;> rfl
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · by_cases h : i = 0
    · subst h
      rw [opp_zero_zero, opp_one_last, xx]
    · rw [opp_zero s i b (by omega) hi, opp_one s (i - 1) b (by omega)]
      congr 1; omega
  · by_cases h : i = 2 * s
    · subst h
      rw [opp_one_last, opp_zero_zero, xx]
    · rw [opp_one s i b (by omega), opp_zero s (i + 1) b (by omega) (by omega)]
      congr 1
  · rw [opp_two, opp_two, Bool.not_not]

def oppP (s : ℕ) : Perm (D s) := Function.Involutive.toPerm (opp s) (opp_opp s)

/-- The circuit: cross the edge, then turn at the vertex. -/
def pi (s : ℕ) : Perm (D s) := (oppP s).trans (rot s)

lemma pi_apply (s : ℕ) (x : D s) : pi s x = rot s (opp s x) := rfl

lemma rot_d (s i : ℕ) (b : Bool) (k : Fin 3) (h : i < 2 * s + 1) :
    rot s (d s i b k) = d s i b (k + if flip s i b then 2 else 1) := by
  have : turn s (d s i b k) = if flip s i b then 2 else 1 := by
    unfold turn; rw [d_val s i b k h]; rfl
  change ((d s i b k).1, (d s i b k).2.1, (d s i b k).2.2 + turn s (d s i b k)) = _
  rw [this]
  rfl

/-! ## One single circuit -/

lemma flip_top (s i : ℕ) (h : i < 2 * s) : flip s i false = false := by
  simp [flip]; omega
lemma flip_top_last (s : ℕ) : flip s (2 * s) false = true := by simp [flip]
lemma flip_even (s i : ℕ) (h : i % 2 = 0) : flip s i true = false := by simp [flip, h]
lemma flip_odd (s i : ℕ) (h : i % 2 = 1) : flip s i true = true := by simp [flip, h]

section
variable (s : ℕ) (hs : 1 ≤ s)
include hs

/-- Darts known to lie on the circuit through the first one. -/
abbrev On (x : D s) : Prop := (pi s).SameCycle (d s 0 false 0) x

omit hs in
/-- One step of the walk: cross the edge to the dart `d s i b k`, then turn. The new dart is in
column `j`, which is `i` possibly written differently. -/
lemma step {x : D s} (h : On s x) {i : ℕ} {b : Bool} {k : Fin 3} (o : opp s x = d s i b k)
    (j : ℕ) {f : Bool} (hf : flip s j b = f) (e : i = j := by omega)
    (hi : i < 2 * s + 1 := by omega) : On s (d s j b (k + if f then 2 else 1)) := by
  have p : pi s x = d s j b (k + if f then 2 else 1) := by
    rw [pi_apply, o, rot_d s i b k hi, e, hf]
  rw [← p]
  exact sameCycle_apply_right.2 h

/-- The ten darts passed while walking down two columns on the bottom side. -/
lemma block (i : ℕ) (odd : i % 2 = 1) (h3 : 3 ≤ i) (hi : i + 2 ≤ 2 * s + 1)
    (h : On s (d s i true 0)) :
    On s (d s (i - 1) true 2) ∧ On s (d s (i - 1) false 0) ∧ On s (d s (i - 2) false 2) ∧
    On s (d s (i - 2) true 1) ∧ On s (d s (i - 1) true 1) ∧ On s (d s i true 2) ∧
    On s (d s i false 0) ∧ On s (d s (i - 1) false 2) ∧ On s (d s (i - 1) true 0) ∧
    On s (d s (i - 2) true 0) := by
  have e1 : (i - 1) % 2 = 0 := by omega
  have e2 : (i - 2) % 2 = 1 := by omega
  have a1 := step s h (opp_zero s i true (by omega) (by omega)) (i - 1) (flip_even s _ e1)
  have a2 := step s a1 (opp_two s _ _) (i - 1) (flip_top s (i - 1) (by omega))
  have a3 := step s a2 (opp_zero s (i - 1) false (by omega) (by omega))
    (i - 2) (flip_top s (i - 2) (by omega))
  have a4 := step s a3 (opp_two s _ _) (i - 2) (flip_odd s _ e2)
  have a5 := step s a4 (opp_one s (i - 2) true (by omega)) (i - 1) (flip_even s (i - 1) e1)
  have a6 := step s a5 (opp_one s (i - 1) true (by omega)) i (flip_odd s i odd)
  have a7 := step s a6 (opp_two s _ _) i (flip_top s i (by omega))
  have a8 := step s a7 (opp_zero s i false (by omega) (by omega))
    (i - 1) (flip_top s (i - 1) (by omega))
  have a9 := step s a8 (opp_two s _ _) (i - 1) (flip_even s _ e1)
  have a10 := step s a9 (opp_zero s (i - 1) true (by omega) (by omega))
    (i - 2) (flip_odd s (i - 2) e2)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

/-- The opening stretch, which differs between the twisted and untwisted ladders. -/
lemma head :
    On s (d s (2 * s) true 2) ∧ On s (d s (2 * s) false 1) ∧ On s (d s 0 true 1) ∧
    On s (d s 1 true 2) ∧ On s (d s 1 false 0) ∧ On s (d s 0 false 2) ∧ On s (d s 0 true 0) ∧
    On s (d s (2 * s) false 0) ∧ On s (d s (2 * s - 1) false 2) ∧ On s (d s (2 * s - 1) true 1) ∧
    On s (d s (2 * s) true 1) ∧ On s (d s 0 false 1) := by
  have x0 : On s (d s 0 false 0) := SameCycle.refl _ _
  have o1 : (2 * s - 1) % 2 = 1 := by omega
  have e0 : (2 * s) % 2 = 0 := by omega
  -- the steps shared by both parities, as functions of their starting point
  have run1 : On s (d s 0 true 1) → On s (d s 1 true 2) ∧ On s (d s 1 false 0) ∧
      On s (d s 0 false 2) ∧ On s (d s 0 true 0) := by
    intro h
    have a1 := step s h (opp_one s 0 true (by omega)) 1 (flip_odd s 1 rfl)
    have a2 := step s a1 (opp_two s _ _) 1 (flip_top s 1 (by omega))
    have a3 := step s a2 (opp_zero s 1 false (by omega) (by omega)) 0 (flip_top s 0 (by omega))
    have a4 := step s a3 (opp_two s _ _) 0 (flip_even s 0 rfl)
    exact ⟨a1, a2, a3, a4⟩
  have run2 : On s (d s (2 * s) false 0) → On s (d s (2 * s - 1) false 2) ∧
      On s (d s (2 * s - 1) true 1) ∧ On s (d s (2 * s) true 1) := by
    intro h
    have a1 := step s h (opp_zero s (2 * s) false (by omega) (by omega))
      (2 * s - 1) (flip_top s (2 * s - 1) (by omega))
    have a2 := step s a1 (opp_two s _ _) (2 * s - 1) (flip_odd s _ o1)
    have a3 := step s a2 (opp_one s (2 * s - 1) true (by omega)) (2 * s) (flip_even s _ (by omega))
    exact ⟨a1, a2, a3⟩
  -- the four edges through the closing end of the ladder, for a given twist
  have across : ∀ t, tw s = t →
      (∀ b, opp s (d s 0 b 0) = d s (2 * s) (xor b t) 1) ∧
      (∀ b, opp s (d s (2 * s) b 1) = d s 0 (xor b t) 0) :=
    fun t e => ⟨fun b => e ▸ opp_zero_zero s b, fun b => e ▸ opp_one_last s b⟩
  by_cases par : s % 2 = 0
  · obtain ⟨z, l⟩ := across true (by simp [tw, par])
    have b1 := step s x0 (z false) (2 * s) (flip_even s _ e0)
    have b2 := step s b1 (opp_two s _ _) (2 * s) (flip_top_last s)
    have b3 := step s b2 (l false) 0 (flip_even s 0 rfl)
    obtain ⟨a1, a2, a3, a4⟩ := run1 b3
    have b4 := step s a4 (z true) (2 * s) (flip_top_last s)
    obtain ⟨c1, c2, c3⟩ := run2 b4
    have b5 := step s c3 (l true) 0 (flip_top s 0 (by omega))
    exact ⟨b1, b2, b3, a1, a2, a3, a4, b4, c1, c2, c3, b5⟩
  · obtain ⟨z, l⟩ := across false (by simp [tw, par])
    have b4 := step s x0 (z false) (2 * s) (flip_top_last s)
    obtain ⟨c1, c2, c3⟩ := run2 b4
    have b3 := step s c3 (l true) 0 (flip_even s 0 rfl)
    obtain ⟨a1, a2, a3, a4⟩ := run1 b3
    have b1 := step s a4 (z true) (2 * s) (flip_even s _ e0)
    have b2 := step s b1 (opp_two s _ _) (2 * s) (flip_top_last s)
    have b5 := step s b2 (l false) 0 (flip_top s 0 (by omega))
    exact ⟨b1, b2, b3, a1, a2, a3, a4, b4, c1, c2, c3, b5⟩

/-- The straight run along the top rail. -/
lemma rail (i : ℕ) (hi : i < 2 * s) : On s (d s i false 1) := by
  induction i with
  | zero => exact (head s hs).2.2.2.2.2.2.2.2.2.2.2
  | succ i ih =>
    exact step s (ih (by omega)) (opp_one s i false (by omega)) (i + 1) (flip_top s _ hi)

lemma turnaround : On s (d s (2 * s) false 2) ∧ On s (d s (2 * s) true 0) ∧
    On s (d s (2 * s - 1) true 0) := by
  have a1 := step s (rail s hs (2 * s - 1) (by omega)) (opp_one s (2 * s - 1) false (by omega))
    (2 * s) (flip_top_last s)
  have a2 := step s a1 (opp_two s _ _) (2 * s) (flip_even s _ (by omega))
  have a3 := step s a2 (opp_zero s (2 * s) true (by omega) (by omega))
    (2 * s - 1) (flip_odd s (2 * s - 1) (by omega))
  exact ⟨a1, a2, a3⟩

/-- Every odd column of the bottom side is reached on the way down. -/
lemma down (m : ℕ) (hm : m < s) : On s (d s (2 * s - 1 - 2 * m) true 0) := by
  induction m with
  | zero => exact (turnaround s hs).2.2
  | succ m ih =>
    have := (block s hs (2 * s - 1 - 2 * m) (by omega) (by omega) (by omega)
      (ih (by omega))).2.2.2.2.2.2.2.2.2
    rwa [show 2 * s - 1 - 2 * m - 2 = 2 * s - 1 - 2 * (m + 1) by omega] at this

lemma odd_bottom (i : ℕ) (odd : i % 2 = 1) (hi : i < 2 * s) : On s (d s i true 0) := by
  have := down s hs ((2 * s - 1 - i) / 2) (by omega)
  rwa [show 2 * s - 1 - 2 * ((2 * s - 1 - i) / 2) = i by omega] at this

lemma last_two : On s (d s 0 true 2) :=
  step s (odd_bottom s hs 1 rfl (by omega)) (opp_zero s 1 true (by omega) (by omega))
    0 (flip_even s 0 rfl)

lemma all_on (x : D s) : On s x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change On s (d s i b k)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := head s hs
  obtain ⟨t1, t2, t3⟩ := turnaround s hs
  have blk : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → _ := fun j a b c =>
    block s hs j a b c (odd_bottom s hs j a (by omega))
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  -- the block based at an odd column `j`, applied to column `i`
  have same : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j →
      On s (d s i true 2) ∧ On s (d s i false 0) := by
    intro j a b c e
    subst e
    have q := blk i a b c
    exact ⟨q.2.2.2.2.2.1, q.2.2.2.2.2.2.1⟩
  have prev : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j - 1 →
      On s (d s i true 2) ∧ On s (d s i false 0) ∧ On s (d s i true 1) ∧
      On s (d s i false 2) ∧ On s (d s i true 0) := by
    intro j a b c e
    subst e
    have q := blk j a b c
    exact ⟨q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1⟩
  have prev2 : ∀ j, j % 2 = 1 → 3 ≤ j → j + 2 ≤ 2 * s + 1 → i = j - 2 →
      On s (d s i false 2) ∧ On s (d s i true 1) := by
    intro j a b c e
    subst e
    have q := blk j a b c
    exact ⟨q.2.2.1, q.2.2.2.1⟩
  by_cases c0 : i = 0
  · subst c0
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [SameCycle.refl _ _, h7, h12, h3, h6, last_two s hs]
  by_cases cl : i = 2 * s
  · subst cl
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [h8, t2, h2, h11, t1, h1]
  by_cases odd : i % 2 = 1
  · rcases hk with rfl | rfl | rfl <;> cases b
    · by_cases c1 : i = 1
      · subst c1; exact h5
      exact (same i odd (by omega) (by omega) rfl).2
    · exact odd_bottom s hs i odd (by omega)
    · exact rail s hs i (by omega)
    · by_cases c1 : i = 2 * s - 1
      · subst c1; exact h10
      exact (prev2 (i + 2) (by omega) (by omega) (by omega) (by omega)).2
    · by_cases c1 : i = 2 * s - 1
      · subst c1; exact h9
      exact (prev2 (i + 2) (by omega) (by omega) (by omega) (by omega)).1
    · by_cases c1 : i = 1
      · subst c1; exact h4
      exact (same i odd (by omega) (by omega) rfl).1
  · have q := prev (i + 1) (by omega) (by omega) (by omega) (by omega)
    rcases hk with rfl | rfl | rfl <;> cases b
    exacts [q.2.1, q.2.2.2.2, rail s hs i (by omega), q.2.2.1, q.2.2.2.1, q.1]

end

/-! ## The currents -/

/-- The two nested zigzags. -/
def j (s i : ℕ) : ℤ :=
  if i < 2 * (s / 2) then
    if i % 2 = 0 then ((i / 2 : ℕ) : ℤ) else 2 * s - ((i / 2 : ℕ) : ℤ)
  else if i = 2 * (s / 2) then ((s / 2 : ℕ) : ℤ)
  else if (i - (2 * (s / 2) + 1)) % 2 = 0 then
    -(2 * s - ((s / 2 : ℕ) : ℤ) - (((i - (2 * (s / 2) + 1)) / 2 : ℕ) : ℤ) + 1)
  else -(((s / 2 : ℕ) : ℤ) + 2 + (((i - (2 * (s / 2) + 1)) / 2 : ℕ) : ℤ))

/-- Rail currents; column `2 s + 1` is column `0` again, with the sides exchanged if twisted. -/
def a (s i : ℕ) : ℤ :=
  if i < 2 * s + 1 then 3 * j s i + 1
  else if s % 2 = 0 then -1 - (3 * j s 0 + 1) else 3 * j s 0 + 1

/-- The current leaving the vertex along a dart. -/
def cur (s : ℕ) (x : D s) : ℤ :=
  if x.2.1 then
    if x.2.2 = 0 then a s x.1.val + 1
    else if x.2.2 = 1 then -a s (x.1.val + 1) - 1
    else a s (x.1.val + 1) - a s x.1.val
  else
    if x.2.2 = 0 then -a s x.1.val
    else if x.2.2 = 1 then a s (x.1.val + 1)
    else a s x.1.val - a s (x.1.val + 1)

lemma cur_d (s i : ℕ) (h : i < 2 * s + 1) :
    cur s (d s i false 0) = -a s i ∧ cur s (d s i false 1) = a s (i + 1) ∧
    cur s (d s i false 2) = a s i - a s (i + 1) ∧ cur s (d s i true 0) = a s i + 1 ∧
    cur s (d s i true 1) = -a s (i + 1) - 1 ∧ cur s (d s i true 2) = a s (i + 1) - a s i := by
  have v : ∀ b k, (d s i b k).1.val = i := fun b k => d_val s i b k h
  have e1 : ∀ b k, (d s i b k).2.1 = b := fun _ _ => rfl
  have e2 : ∀ b k, (d s i b k).2.2 = k := fun _ _ => rfl
  unfold cur
  simp only [v, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

lemma j_zero (s : ℕ) : j s 0 = 0 := by
  unfold j; split_ifs <;> omega

lemma a_zero (s : ℕ) : a s 0 = 1 := by
  rw [a, if_pos (by omega), j_zero]; rfl

lemma a_last (s : ℕ) : a s (2 * s + 1) = if s % 2 = 0 then -2 else 1 := by
  rw [a, if_neg (by omega), j_zero]; rfl

/-- Opposite darts carry opposite currents. -/
lemma cur_opp (s : ℕ) (x : D s) : cur s (opp s x) = -cur s x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change cur s (opp s (d s i b k)) = -cur s (d s i b k)
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have main : ∀ b, cur s (d s 0 (xor b (tw s)) 0) = -cur s (d s (2 * s) b 1) := by
    intro b
    have c0 := cur_d s 0 (by omega)
    have cl := cur_d s (2 * s) (by omega)
    have z := a_zero s
    have l := a_last s
    by_cases par : s % 2 = 0
    · have t : tw s = true := by simp [tw, par]
      rw [if_pos par] at l
      cases b <;> simp only [t, Bool.false_xor, Bool.true_xor, Bool.not_true] <;> omega
    · have t : tw s = false := by simp [tw, par]
      rw [if_neg par] at l
      cases b <;> simp only [t, Bool.xor_false] <;> omega
  rcases hk with rfl | rfl | rfl
  · by_cases h : i = 0
    · subst h
      rw [opp_zero_zero]
      have := main (xor b (tw s))
      have xx : xor (xor b (tw s)) (tw s) = b := by cases b <;> cases tw s <;> rfl
      rw [xx] at this
      omega
    · rw [opp_zero s i b (by omega) hi]
      have c1 := cur_d s i hi
      have c2 := cur_d s (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at c2
      cases b <;> omega
  · by_cases h : i = 2 * s
    · subst h
      rw [opp_one_last]
      exact main b
    · rw [opp_one s i b (by omega)]
      have c1 := cur_d s i hi
      have c2 := cur_d s (i + 1) (by omega)
      cases b <;> omega
  · rw [opp_two]
    have c1 := cur_d s i hi
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- Kirchhoff's law. -/
lemma cur_sum (s : ℕ) (x : D s) : cur s x + cur s (rot s x) + cur s (rot s (rot s x)) = 0 := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change cur s (d s i b k) + cur s (rot s (d s i b k)) + cur s (rot s (rot s (d s i b k))) = 0
  rw [rot_d _ _ _ _ hi, rot_d _ _ _ _ hi]
  have c := cur_d s i hi
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> cases b <;> cases flip s i _ <;>
    simp only [Bool.false_eq_true, if_false, if_true, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 + 1 = 1 from rfl] <;> omega

lemma rot_three (s : ℕ) (x : D s) : rot s (rot s (rot s x)) = x := by
  rw [← d_self s x]
  obtain ⟨⟨i, hi⟩, b, k⟩ := x
  change rot s (rot s (rot s (d s i b k))) = d s i b k
  rw [rot_d _ _ _ _ hi, rot_d _ _ _ _ hi, rot_d _ _ _ _ hi]
  congr 1
  have : ∀ k t : Fin 3, k + t + t + t = k := by decide
  exact this _ _

/-- Every rung difference occurs. -/
lemma rung (s k : ℕ) (hs : 1 ≤ s) (h1 : 1 ≤ k) (h2 : k ≤ 2 * s + 1) :
    ∃ i < 2 * s + 1, a s (i + 1) - a s i = 3 * k ∨ a s (i + 1) - a s i = -(3 * k) := by
  by_cases c1 : k = 2 * s + 1
  · refine ⟨2 * (s / 2), by omega, Or.inr ?_⟩
    rw [a, a, if_pos (by omega), if_pos (by omega)]
    unfold j
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
    omega
  by_cases c2 : k = 2 * s - 2 * (s / 2)
  · refine ⟨2 * s, by omega, ?_⟩
    have v : j s (2 * s) = -(s + 1) := by
      unfold j
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    have w : a s (2 * s) = 3 * j s (2 * s) + 1 := by rw [a, if_pos (by omega)]
    rw [a_last, w, v]
    split <;> omega
  refine ⟨2 * s - k, by omega, ?_⟩
  rw [a, a, if_pos (by omega), if_pos (by omega)]
  unfold j
  split_ifs <;> omega

/-- Every pair `{r, -1 - r}` is met by the rails. -/
lemma rails (s r : ℕ) (h : r ≤ 2 * s) :
    ∃ i < 2 * s + 1, j s i = r ∨ j s i = -1 - r := by
  by_cases c1 : r < s / 2
  · refine ⟨2 * r, by omega, Or.inl ?_⟩
    unfold j; rw [if_pos (by omega), if_pos (by omega)]; omega
  by_cases c2 : r = s / 2
  · refine ⟨2 * (s / 2), by omega, Or.inl ?_⟩
    unfold j; rw [if_neg (by omega), if_pos rfl]; omega
  by_cases c3 : 2 * s - s / 2 < r
  · refine ⟨2 * (2 * s - r) + 1, by omega, Or.inl ?_⟩
    unfold j; rw [if_pos (by omega), if_neg (by omega)]; omega
  by_cases c4 : s < r
  · refine ⟨2 * (s / 2) + 1 + 2 * (2 * s - s / 2 - r), by omega, Or.inr ?_⟩
    unfold j; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · refine ⟨2 * (s / 2) + 2 + 2 * (r - s / 2 - 1), by omega, Or.inr ?_⟩
    unfold j; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-- Every nonzero integer of absolute value at most `6 s + 3` is a current. -/
lemma cur_surj (s : ℕ) (hs : 1 ≤ s) (z : ℤ) (h0 : z ≠ 0) (h1 : -(6 * s + 3) ≤ z)
    (h2 : z ≤ 6 * s + 3) : ∃ x : D s, cur s x = z := by
  have neg : ∀ w : ℤ, (∃ x : D s, cur s x = w) → ∃ x : D s, cur s x = -w := by
    rintro w ⟨x, rfl⟩
    exact ⟨opp s x, cur_opp s x⟩
  have one : ∀ w : ℤ, w % 3 = 1 → -(6 * s + 2) ≤ w → w ≤ 6 * s + 1 → ∃ x : D s, cur s x = w := by
    intro w m l u
    set t := w / 3 with ht
    obtain ⟨r, hr, e⟩ : ∃ r : ℕ, r ≤ 2 * s ∧ (t = r ∨ t = -1 - r) := by
      by_cases c : 0 ≤ t
      · exact ⟨t.toNat, by omega, Or.inl (by omega)⟩
      · exact ⟨(-1 - t).toNat, by omega, Or.inr (by omega)⟩
    obtain ⟨i, hi, q⟩ := rails s r hr
    have c := cur_d s i hi
    have ai : a s i = 3 * j s i + 1 := by rw [a, if_pos hi]
    by_cases same : j s i = t
    · have := neg _ ⟨d s i false 0, c.1⟩
      rw [neg_neg, ai, same] at this
      rwa [show w = 3 * t + 1 by omega]
    · have := neg _ ⟨d s i true 0, c.2.2.2.1⟩
      rw [ai] at this
      rwa [show w = -(3 * j s i + 1 + 1) by omega]
  have m : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases m with m | m | m
  · obtain ⟨k, k1, k2, e⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * s + 1 ∧ (z = 3 * k ∨ z = -(3 * k)) := by
      by_cases c : 0 ≤ z
      · exact ⟨(z / 3).toNat, by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨(-z / 3).toNat, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨i, hi, q⟩ := rung s k hs k1 k2
    have c := cur_d s i hi
    have base : ∃ x : D s, cur s x = a s (i + 1) - a s i := ⟨_, c.2.2.2.2.2⟩
    by_cases same : a s (i + 1) - a s i = z
    · rwa [same] at base
    · have := neg _ base
      rwa [show -(a s (i + 1) - a s i) = z by omega] at this
  · exact one z m (by omega) (by omega)
  · have := neg _ (one (-z) (by omega) (by omega) (by omega))
    rwa [neg_neg] at this

/-! ## The embedding -/

theorem exact_nine (s : ℕ) (hs : 1 ≤ s) : genus (12 * s + 9) = 12 * s ^ 2 + 9 * s + 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = 12 * s + 9 := ⟨_, rfl⟩
  rw [← hn]
  have : NeZero n := ⟨by omega⟩
  -- the current of a dart is read in `Z_n`, multiplied by `-2`
  let f : D s → ZMod n := fun x => ((-2 * cur s x : ℤ) : ZMod n)
  have fopp : ∀ x, f (opp s x) = -f x := fun x => by
    simp only [f, cur_opp]; push_cast; ring
  have fsum : ∀ x, f x + f (rot s x) + f (rot s (rot s x)) = 0 := fun x => by
    have h := congrArg (fun w : ℤ => ((-2 * w : ℤ) : ZMod n)) (cur_sum s x)
    simp only [mul_add, mul_zero, Int.cast_add, Int.cast_zero] at h
    exact h
  have fsurj : ∀ z : ZMod n, z ≠ 0 → z ≠ 1 → z ≠ -1 → ∃ x, f x = z := by
    intro z z0 z1 zm
    have hv : ((z.val : ℕ) : ZMod n) = z := ZMod.natCast_zmod_val z
    have hlt : z.val < n := ZMod.val_lt z
    have v0 : z.val ≠ 0 := fun e => z0 (by rw [← hv, e, Nat.cast_zero])
    have v1 : z.val ≠ 1 := fun e => z1 (by rw [← hv, e, Nat.cast_one])
    have vm : z.val ≠ n - 1 := fun e => zm (by
      rw [← hv, e, Nat.cast_sub (by omega), ZMod.natCast_self]; simp)
    obtain ⟨w, w0, l, u, e⟩ : ∃ w : ℤ, w ≠ 0 ∧ -(6 * s + 3 : ℤ) ≤ w ∧ w ≤ 6 * s + 3 ∧
        (-2 * w = z.val ∨ -2 * w = z.val - n) := by
      rcases Nat.even_or_odd' z.val with ⟨t, h | h⟩
      · exact ⟨-t, by omega, by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨(6 * s + 4 : ℤ) - t, by omega, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨x, hx⟩ := cur_surj s hs w w0 l u
    refine ⟨x, ?_⟩
    simp only [f, hx]
    rcases e with e | e <;> rw [e] <;> simp [hv]
  have card : Fintype.card (D s) = 1 * (n - 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have := exact_of_current_graph n 1 (by omega) (one_dvd _) (oppP s) (rot s) f (fun _ => 0)
    (opp_opp s) (rot_three s) fopp fsum (fun _ => rfl) (fun _ => Subsingleton.elim _ _)
    (fun _ z a b c => (fsurj z a b c).imp fun _ h => ⟨Subsingleton.elim _ _, h⟩) card
    (fun x y _ => (all_on s hs x).symm.trans (all_on s hs y))
    (12 * s ^ 2 + 9 * s + 1)
    (by rw [show (n : ℤ) = 12 * s + 9 by exact_mod_cast hn]; push_cast; ring)
  omega

end A393289.Nine

-- ===== NineAll

/-! All `n ≡ 9 (mod 12)`: the general ladder plus the case `n = 9`. -/

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

def tab9 : Fin 9 → List (Fin 9) :=
  ![[6, 4, 7, 3, 5, 2],
    [7, 5, 8, 4, 6, 3],
    [8, 6, 0, 5, 7, 4],
    [0, 7, 1, 6, 8, 5],
    [1, 8, 2, 7, 0, 6],
    [2, 0, 3, 8, 1, 7],
    [3, 1, 4, 0, 2, 8],
    [4, 2, 5, 1, 3, 0],
    [5, 3, 6, 2, 4, 1]]

instance : DecidableRel (adjc 9) := fun u v => by unfold adjc adj; infer_instance

theorem small9 : genus 9 = 2 := by
  have nd : ∀ v, (tab9 v).Nodup ∧ 2 ≤ (tab9 v).length := by decide +kernel
  have sp : ∀ v, (tab9 v).formPerm.support = (tab9 v).toFinset := fun v => by
    refine List.support_formPerm_of_nodup _ (nd v).1 (fun x e => ?_)
    have := (nd v).2
    rw [e] at this
    simp at this
  have mem : ∀ v u, u ∈ tab9 v ↔ adjc 9 v u := by decide +kernel
  have tri : ∀ u v, adjc 9 u v →
      (tab9 ((tab9 v).formPerm u)).formPerm v = u ∧
      (tab9 u).formPerm ((tab9 v).formPerm u) = v := by decide +kernel
  exact exact_of_cycle_triangulation (n := 9) (by norm_num) (fun v => (tab9 v).formPerm)
    (fun v => List.isCycle_formPerm (nd v).1 (nd v).2)
    (fun v u => by rw [sp, List.mem_toFinset]; exact mem v u) tri 1 (by norm_num)

theorem genus_nine_mod (s : ℕ) : genus (12 * s + 9) = 12 * s ^ 2 + 9 * s + 2 := by
  by_cases h : s = 0
  · subst h
    simpa using small9
  exact Nine.exact_nine s (by omega)

theorem conjecture_of_mod_nine (n : ℕ) (h : n % 12 = 9) :
    (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 12 * s + 9 := ⟨n / 12, by omega⟩
  rw [if_neg (by omega), genus_nine_mod]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; ring_nf; linarith
  · rw [div_le_iff₀ (by norm_num)]; ring_nf; linarith

end A393289

theorem OMA.solution : OMA.R_oeis_a393289_R1.H3 := by
  intro n hn h
  have e := A393289.conjecture_of_mod_nine n h
  rw [if_neg (by omega)] at e
  exact e.le
