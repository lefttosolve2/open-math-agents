import OMAStatements.S_oeis_a393289

-- Reduction oeis-a393289.R1 of A393289: Genus of the n-path complement graph.
-- Credit: @L-sky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main supplies the Euler lower bound for every n of at least 8, including the existence of a
-- rotation system with an integral genus. What remains is the exceptional order n = 10 (H1) and
-- the matching upper bound for the other orders, split by n mod 12 into the residue 0 (H2), the
-- residue 9 (H3) and all the others (H4).

namespace OMA.R_oeis_a393289_R1

open Equiv Equiv.Perm OMA.S_oeis_a393289

/-- The exceptional order. -/
def H1 : Prop := OMA.S_oeis_a393289.genus 10 = 3

/-- Upper bound for n divisible by 12. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n % 12 = 0 →
  (OMA.S_oeis_a393289.genus n : ℤ) ≤ ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- Upper bound for n congruent to 9 modulo 12. -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → n % 12 = 9 →
  (OMA.S_oeis_a393289.genus n : ℤ) ≤ ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- Upper bound for every other order except 10. -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n → n ≠ 10 → n % 12 ≠ 0 → n % 12 ≠ 9 →
  (OMA.S_oeis_a393289.genus n : ℤ) ≤ ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-! ## Orbits of a permutation without fixed points -/

section Orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma quot_mk_eq_iff (f : Perm α) (r : α → α → Prop) (hr : ∀ p q, r p q ↔ q = f p) (x y : α) :
    Quot.mk r x = Quot.mk r y ↔ f.SameCycle x y := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      rw [hr] at hab
      subst hab
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    | refl a => exact SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    subst hk
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (Quot.sound ?_)
      rw [hr, pow_succ', Perm.mul_apply]

lemma card_cycleType_eq_card_quot (f : Perm α) (hf : ∀ x, f x ≠ x) (r : α → α → Prop)
    (hr : ∀ p q, r p q ↔ q = f p) :
    Multiset.card f.cycleType = Nat.card (Quot r) := by
  have hsupp : ∀ x, x ∈ f.support := fun x => mem_support.2 (hf x)
  have hmem : ∀ x, f.cycleOf x ∈ f.cycleFactorsFinset := fun x =>
    cycleOf_mem_cycleFactorsFinset_iff.2 (hsupp x)
  let g : Quot r → f.cycleFactorsFinset :=
    Quot.lift (fun x => ⟨f.cycleOf x, hmem x⟩) (fun a b hab => by
      have h := (quot_mk_eq_iff f r hr a b).1 (Quot.sound hab)
      exact Subtype.ext h.cycleOf_eq)
  have hg : Function.Bijective g := by
    constructor
    · intro a b
      induction a using Quot.ind with | mk x => ?_
      induction b using Quot.ind with | mk y => ?_
      intro h
      have h' : f.cycleOf x = f.cycleOf y := congrArg Subtype.val h
      rw [quot_mk_eq_iff f r hr]
      have : y ∈ (f.cycleOf x).support := by
        rw [h', mem_support_cycleOf_iff]
        exact ⟨SameCycle.refl _ _, hsupp y⟩
      exact (mem_support_cycleOf_iff.1 this).1
    · rintro ⟨c, hc⟩
      have hc' := mem_cycleFactorsFinset_iff.1 hc
      obtain ⟨x, hx, -⟩ := hc'.1
      have hxc : x ∈ c.support := mem_support.2 hx
      refine ⟨Quot.mk r x, Subtype.ext ?_⟩
      exact (cycle_is_cycleOf hxc hc).symm
  rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_coe,
    cycleType_def, Multiset.card_map]
  rfl

lemma sign_eq_of_fixedPointFree (f : Perm α) (hf : ∀ x, f x ≠ x) (r : α → α → Prop)
    (hr : ∀ p q, r p q ↔ q = f p) :
    sign f = (-1) ^ (Fintype.card α + Nat.card (Quot r)) := by
  have hs : f.support = Finset.univ := by
    ext x; simp [hf x]
  rw [sign_of_cycleType, sum_cycleType, hs, Finset.card_univ,
    card_cycleType_eq_card_quot f hf r hr]

lemma sign_involution (f : Perm α) (hf : ∀ x, f x ≠ x) (h2 : f ^ 2 = 1) :
    ∃ k, Fintype.card α = 2 * k ∧ sign f = (-1) ^ k := by
  have hs : f.support = Finset.univ := by
    ext x; simp [hf x]
  have hall : ∀ m ∈ f.cycleType, m = 2 := by
    intro m hm
    have h1 : m ∣ 2 := (dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one h2)
    have h3 := two_le_of_mem_cycleType hm
    have h4 := Nat.le_of_dvd (by norm_num) h1
    omega
  have hrep : f.cycleType = Multiset.replicate (Multiset.card f.cycleType) 2 :=
    Multiset.eq_replicate_card.2 hall
  have hsum : Fintype.card α = 2 * Multiset.card f.cycleType := by
    have := sum_cycleType f
    rw [hs, Finset.card_univ] at this
    rw [← this]
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  refine ⟨Multiset.card f.cycleType, hsum, ?_⟩
  rw [sign_of_cycleType, sum_cycleType, hs, Finset.card_univ, hsum, pow_add, pow_mul]
  simp

end Orbits

/-! ## Darts -/

variable {n : ℕ}

lemma adj_symm {i j : Fin n} (h : adj n i j) : adj n j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma card_dart (hn : 1 ≤ n) : Nat.card (Dart n) = (n - 1) * (n - 2) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let diag : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let up : Finset (Fin (m+1) × Fin (m+1)) :=
    Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let down : Finset (Fin (m+1) × Fin (m+1)) :=
    Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hbad : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2)
      = diag ∪ up ∪ down := by
    ext ⟨i, j⟩
    have hmemf : (i, j) ∈ Finset.univ.filter
        (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) ↔ ¬ adj (m+1) i j := by simp
    rw [hmemf]
    simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq,
      diag, up, down]
    unfold adj
    constructor
    · intro h
      by_cases h1 : i = j
      · exact Or.inl (Or.inl ⟨i, rfl, h1⟩)
      by_cases h2 : i.val + 1 = j.val
      · refine Or.inl (Or.inr ⟨⟨i.val, by omega⟩, ?_, ?_⟩)
        · exact Fin.ext rfl
        · exact Fin.ext (by simpa using h2)
      have h3 : j.val + 1 = i.val := by
        by_contra h3
        exact h ⟨h1, h2, h3⟩
      refine Or.inr ⟨⟨j.val, by omega⟩, ?_, ?_⟩
      · exact Fin.ext (by simpa using h3)
      · exact Fin.ext rfl
    · rintro ((⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) | ⟨a, rfl, rfl⟩) h
      · exact h.1 rfl
      · exact h.2.1 (by simp)
      · exact h.2.2 (by simp)
  have hd : diag.card = m + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact (Prod.mk.inj h).1
  have hu : up.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.castSucc_injective _ (Prod.mk.inj h).1
  have hw : down.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.succ_injective _ (Prod.mk.inj h).1
  have h1 : Disjoint diag up := by
    rw [Finset.disjoint_left]
    simp only [diag, up, Finset.mem_image, Finset.mem_univ, true_and]
    rintro p ⟨a, rfl⟩ ⟨b, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have := congrArg Fin.val (h1.trans h2.symm)
    simp at this
  have h2 : Disjoint (diag ∪ up) down := by
    rw [Finset.disjoint_left]
    simp only [diag, up, down, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro p (⟨a, rfl⟩ | ⟨a, rfl⟩) ⟨b, h⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := congrArg Fin.val (h1.trans h2.symm)
      simp at this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have e1 := congrArg Fin.val h1
      have e2 := congrArg Fin.val h2
      simp at e1 e2
      omega
  have hbadc : (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2)).card
      = 3 * m + 1 := by
    rw [hbad, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, hd, hu, hw]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hbadc, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)) (by simp)]
  rcases m with _ | k
  · simp at htot ⊢; omega
  · have e1 : k + 1 + 1 - 1 = k + 1 := by omega
    have e2 : k + 1 + 1 - 2 = k := by omega
    rw [e1, e2]
    nlinarith

/-! ## Face tracing and rotation -/

variable (σ : Fin n → Perm (Fin n))

lemma adj_apply (h : IsRot n σ) {u v : Fin n} (huv : adj n v u) : adj n v (σ v u) := by
  have hu : u ∈ (σ v).support := by rw [(h v).2]; simpa using huv
  have := apply_mem_support.2 hu
  rw [(h v).2] at this
  simpa using this

lemma apply_ne (h : IsRot n σ) {u v : Fin n} (huv : adj n v u) : σ v u ≠ u := by
  have hu : u ∈ (σ v).support := by rw [(h v).2]; simpa using huv
  exact mem_support.1 hu

lemma exists_rev : ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.2, p.1.1) :=
  ⟨Function.Involutive.toPerm (fun p => ⟨(p.1.2, p.1.1), adj_symm p.2⟩) (fun _ => rfl), fun _ => rfl⟩

lemma exists_rot (h : IsRot n σ) :
    ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.1, σ p.1.1 p.1.2) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨(p.1.1, σ p.1.1 p.1.2), adj_apply σ h p.2⟩) ?_, fun _ => rfl⟩
  apply Finite.injective_iff_bijective.1
  intro p q hpq
  have h' := Subtype.ext_iff.1 hpq
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  rw [← h1] at h2
  exact Subtype.ext (Prod.ext h1 ((σ p.1.1).injective h2))

lemma exists_face (h : IsRot n σ) :
    ∃ f : Perm (Dart n), ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1) := by
  obtain ⟨a, ha⟩ := exists_rev (n := n)
  obtain ⟨b, hb⟩ := exists_rot σ h
  refine ⟨b * a, fun p => ?_⟩
  rw [Perm.mul_apply, hb, ha]

lemma face_ne (h : IsRot n σ) (f : Perm (Dart n))
    (hf : ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1)) (p : Dart n) : f p ≠ p := by
  intro e
  have := congrArg (fun d : Dart n => d.1.1) e
  simp only [hf] at this
  exact p.2.1 this.symm

lemma face_face_ne (h : IsRot n σ) (f : Perm (Dart n))
    (hf : ∀ p, (f p).1 = (p.1.2, σ p.1.2 p.1.1)) (p : Dart n) : f (f p) ≠ p := by
  intro e
  have e' := congrArg Subtype.val e
  rw [hf, hf] at e'
  exact apply_ne σ h (adj_symm p.2) (Prod.mk.inj e').1

/-- Every face has length at least three. -/
lemma three_mul_faces_le (h : IsRot n σ) : 3 * faces n σ ≤ Nat.card (Dart n) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_face σ h
  have hrel : ∀ p q : Dart n, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = f p := fun p q => by
    rw [Subtype.ext_iff, hf]
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  let g : Quot r × Fin 3 → Dart n := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot r) (i : ℕ), Quot.mk r ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f r hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    have hcd : c = d := by
      rw [← key c i.val, ← key d j.val]
      exact congrArg _ e
    subst hcd
    have : i = j := by
      have a := face_ne σ h f hf c.out
      have b := face_face_ne σ h f hf c.out
      have a' := face_ne σ h f hf (f c.out)
      revert e
      fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
        first
          | exact a e | exact a e.symm | exact b e | exact b e.symm
          | exact a' e | exact a' e.symm
    rw [this]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
  unfold faces
  change 3 * Nat.card (Quot r) ≤ _
  omega

/-- The Euler characteristic of any rotation system is even. -/
lemma parity (hn : 8 ≤ n) (h : IsRot n σ) :
    ∃ k, Nat.card (Dart n) = 2 * k ∧ Even (faces n σ + n + k) := by
  classical
  have : Fintype (Dart n) := Fintype.ofFinite _
  obtain ⟨rot, hrotv⟩ := exists_rot σ h
  obtain ⟨rev, hrevv⟩ := exists_rev (n := n)
  obtain ⟨face, hfacev⟩ := exists_face σ h
  have hrel : ∀ p q : Dart n, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = face p := fun p q => by
    rw [Subtype.ext_iff, hfacev]
  -- the orbits of `rot` are the vertices
  let r : Dart n → Dart n → Prop := fun p q => q = rot p
  have hpow : ∀ (p : Dart n) (i : ℕ),
      ((rot ^ i) p).1 = (p.1.1, (σ p.1.1 ^ i) p.1.2) := by
    intro p i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      rw [hrotv, ih]
  have hrotne : ∀ p, rot p ≠ p := by
    intro p e
    have := congrArg (fun d : Dart n => d.1.2) e
    simp only [hrotv] at this
    exact apply_ne σ h p.2 this
  have hvert : Nat.card (Quot r) = n := by
    let g : Quot r → Fin n := Quot.lift (fun p => p.1.1) (fun a b hab => by
      subst hab; simp only [hrotv])
    have hg : Function.Bijective g := by
      constructor
      · intro a b
        induction a using Quot.ind with | mk p => ?_
        induction b using Quot.ind with | mk q => ?_
        intro e
        change p.1.1 = q.1.1 at e
        rw [quot_mk_eq_iff (rot) r (fun _ _ => Iff.rfl)]
        have hp : σ p.1.1 p.1.2 ≠ p.1.2 := apply_ne σ h p.2
        have hq : σ p.1.1 q.1.2 ≠ q.1.2 := by rw [e]; exact apply_ne σ h q.2
        obtain ⟨i, hi⟩ := ((h p.1.1).1.sameCycle hp hq).exists_nat_pow_eq
        have : (rot ^ i) p = q := by
          apply Subtype.ext
          rw [hpow, hi, e]
        rw [← this]
        exact sameCycle_pow_right.2 (SameCycle.refl _ _)
      · intro v
        obtain ⟨u, hu, -⟩ := (h v).1
        have : u ∈ (σ v).support := mem_support.2 hu
        rw [(h v).2] at this
        exact ⟨Quot.mk r ⟨(v, u), by simpa using this⟩, rfl⟩
    rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrot := sign_eq_of_fixedPointFree (rot) hrotne r (fun _ _ => Iff.rfl)
  have hface := sign_eq_of_fixedPointFree face (face_ne σ h face hfacev)
    (fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)) hrel
  have hrevne : ∀ p : Dart n, rev p ≠ p := by
    intro p e
    have := congrArg (fun d : Dart n => d.1.1) e
    simp only [hrevv] at this
    exact p.2.1 this.symm
  have hrev2 : (rev : Perm (Dart n)) ^ 2 = 1 := by
    ext1 p
    apply Subtype.ext
    rw [pow_two, Perm.mul_apply, hrevv, hrevv, Perm.one_apply]
  obtain ⟨k, hk, hsrev⟩ := sign_involution rev hrevne hrev2
  have hmul : face = rot * rev := by
    ext1 p
    apply Subtype.ext
    rw [Perm.mul_apply, hrotv, hrevv, hfacev]
  rw [hmul, Equiv.Perm.sign_mul, hrot, hsrev, hvert] at hface
  refine ⟨k, by rw [Nat.card_eq_fintype_card, hk], ?_⟩
  change (-1 : ℤˣ) ^ (Fintype.card (Dart n) + n) * (-1) ^ k
    = (-1) ^ (Fintype.card (Dart n) + faces n σ) at hface
  rw [← pow_add, pow_add, pow_add, pow_add, hk, pow_mul] at hface
  simp only [even_two, Even.neg_pow, one_pow, one_mul] at hface
  rw [← pow_add] at hface
  have : (-1 : ℤˣ) ^ (faces n σ + n + k) = 1 := by
    rw [add_assoc, pow_add, ← hface, ← pow_add, ← two_mul, pow_mul]
    simp
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 this

/-! ## Consequences for `genus` -/

/-- Euler lower bound for every rotation system realising genus `g`. -/
theorem bound_of_rotation (hn : 8 ≤ n) (h : IsRot n σ) (g : ℕ)
    (e : 2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)) :
    ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ ≤ (g : ℤ) := by
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have hDz : (Nat.card (Dart n) : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    rw [hD, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have h3z : 3 * (faces n σ : ℤ) ≤ (Nat.card (Dart n) : ℤ) := by exact_mod_cast h3
  have key : (n : ℤ) ^ 2 - 9 * n + 14 ≤ 12 * g := by nlinarith
  rw [Int.ceil_le, div_le_iff₀ (by norm_num)]
  have : (n : ℚ) ^ 2 - 9 * n + 14 ≤ 12 * g := by exact_mod_cast key
  push_cast
  linarith

lemma exists_isRot (hn : 8 ≤ n) : ∃ σ : Fin n → Perm (Fin n), IsRot n σ := by
  classical
  have : ∀ v : Fin n, ∃ τ : Perm (Fin n),
      τ.IsCycle ∧ τ.support = Finset.univ.filter (fun u => adj n v u) := by
    intro v
    set s := Finset.univ.filter (fun u => adj n v u) with hs
    have hcard : 2 ≤ s.card := by
      have : 1 < s.card := by
        rw [Finset.one_lt_card]
        have far : ∀ w : Fin n, v.val + 2 ≤ w.val ∨ w.val + 2 ≤ v.val → w ∈ s := by
          intro w hw
          rw [hs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, by omega, by omega⟩
          intro e; subst e; omega
        have hv := v.isLt
        by_cases hlo : v.val < 4
        · refine ⟨⟨6, by omega⟩, far _ (Or.inl (by simp; omega)),
            ⟨7, by omega⟩, far _ (Or.inl (by simp; omega)), by simp [Fin.ext_iff]⟩
        · refine ⟨⟨0, by omega⟩, far _ (Or.inr (by simp; omega)),
            ⟨1, by omega⟩, far _ (Or.inr (by simp; omega)), by simp [Fin.ext_iff]⟩
      omega
    have hlen : 2 ≤ s.toList.length := by rw [Finset.length_toList]; exact hcard
    refine ⟨s.toList.formPerm, List.isCycle_formPerm s.nodup_toList hlen, ?_⟩
    rw [List.support_formPerm_of_nodup _ s.nodup_toList, Finset.toList_toFinset]
    intro x e
    rw [e] at hlen
    simp at hlen
  choose τ hτ using this
  exact ⟨τ, hτ⟩

/-- The set whose infimum defines `genus` is nonempty. -/
lemma genus_set_nonempty (hn : 8 ≤ n) :
    {g : ℕ | ∃ σ : Fin n → Perm (Fin n), IsRot n σ ∧
      2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)}.Nonempty := by
  obtain ⟨σ, h⟩ := exists_isRot hn
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  refine ⟨(k + 2 - (n + faces n σ)) / 2, σ, h, ?_⟩
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [hk]
  omega

/-- Euler lower bound. -/
lemma genus_lower_bound (n : ℕ) (hn : 8 ≤ n) :
    ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ ≤ (OMA.S_oeis_a393289.genus n : ℤ) := by
  obtain ⟨σ, h, e⟩ := Nat.sInf_mem (genus_set_nonempty hn)
  exact bound_of_rotation σ hn h _ e

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a393289.main := by
  intro h1 h2 h3 h4 n hn
  split_ifs with h10
  · subst h10
    exact_mod_cast h1
  · refine le_antisymm ?_ (genus_lower_bound n hn)
    by_cases a : n % 12 = 0
    · exact h2 n hn a
    by_cases b : n % 12 = 9
    · exact h3 n hn b
    exact h4 n hn h10 a b

end OMA.R_oeis_a393289_R1
