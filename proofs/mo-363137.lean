import OMAStatements.S_mo_363137

namespace MO363137

open Finset OMA.S_mo_363137

noncomputable section

private abbrev q0 (n : ℕ) := Finpartition (univ : Finset (Fin n))

private theorem q1 {n : ℕ} {P Q : q0 n} :
    P ≤ Q ↔ ∀ x y, P.part x = P.part y → Q.part x = Q.part y := by
  constructor
  · intro h x y hxy
    obtain ⟨t, ht, hxt⟩ := h (P.part_mem.mpr (mem_univ x))
    have hx := Q.part_eq_of_mem ht (hxt (P.mem_part (mem_univ x)))
    have hyt : y ∈ t := hxt (hxy.symm ▸ P.mem_part (mem_univ y))
    exact hx.trans (Q.part_eq_of_mem ht hyt).symm
  · intro h p hp
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
    refine ⟨Q.part x, Q.part_mem.mpr (mem_univ x), ?_⟩
    intro y hy
    apply (Q.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr
    exact h y x ((P.part_eq_of_mem hp hy).trans (P.part_eq_of_mem hp hx).symm)

private abbrev q2 {n : ℕ} (f : Fin n → Fin n) : DecidableRel (Setoid.ker f).r :=
  fun x y => inferInstanceAs (Decidable (f x = f y))

private def q3 {n : ℕ} (f : Fin n → Fin n) : q0 n := by
  letI : DecidableRel (Setoid.ker f).r := q2 f
  exact Finpartition.ofSetoid (Setoid.ker f)

private theorem q4 {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :
    y ∈ (q3 f).part x ↔ f x = f y := by
  let : DecidableRel (Setoid.ker f).r := q2 f
  unfold q3
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)

private theorem q5 {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :
    (q3 f).part x = (q3 f).part y ↔ f x = f y :=
  ((q3 f).mem_part_iff_part_eq_part (mem_univ x) (mem_univ y)).symm.trans
    ((q4 f y x).trans eq_comm)

private theorem q6 {n : ℕ} (f : Fin n → Fin n) (P : q0 n) :
    q3 f ≤ P ↔ ∀ x y, f x = f y → P.part x = P.part y := by
  simp only [q1, q5]

private abbrev q7 {n : ℕ} (B : Finset (Fin n)) := {x : Fin n // x ∉ B}
private abbrev q8 {n : ℕ} (B : Finset (Fin n)) := {x : Fin n // x ∈ B}
private abbrev q9 {n : ℕ} (B : Finset (Fin n)) := q7 B → q8 B

private def full {n : ℕ} (B : Finset (Fin n)) (f : q9 B) (x : Fin n) : Fin n :=
  if h : x ∈ B then x else (f ⟨x, h⟩).val

private theorem qa {n : ℕ} (B : Finset (Fin n)) (f : q9 B) (x : q8 B) :
    full B f x = x := by
  simp [full, x.property]

private theorem qb {n : ℕ} (B : Finset (Fin n)) (f : q9 B) (x : q7 B) :
    full B f x = f x := by
  simp [full, x.property]

private theorem qc {n : ℕ} (B : Finset (Fin n)) (f : q9 B) (x : Fin n) :
    full B f x ∈ B := by
  by_cases h : x ∈ B
  · exact (qa B f ⟨x, h⟩).symm ▸ h
  · rw [qb B f ⟨x, h⟩]
    exact (f ⟨x, h⟩).property

private def qd {n : ℕ} (B : Finset (Fin n)) (f : q9 B) : q0 n :=
  q3 (full B f)

private theorem qe {n : ℕ} (B : Finset (Fin n)) (f : q9 B) :
    Separates B (qd B f) := by
  intro p hp
  obtain ⟨x, hx⟩ := (qd B f).nonempty_of_mem_parts hp
  rw [← (qd B f).part_eq_of_mem hp hx]
  apply Finset.card_eq_one.mpr
  refine ⟨full B f x, ?_⟩
  ext y
  apply Iff.trans Finset.mem_inter
  rw [Finset.mem_singleton]
  change (y ∈ (q3 (full B f)).part x ∧ y ∈ B) ↔ _
  rw [q4]
  constructor
  · rintro ⟨hf, hy⟩
    rw [qa B f ⟨y, hy⟩] at hf
    exact hf.symm
  · rintro rfl
    have hm := qc B f x
    exact ⟨(qa B f ⟨full B f x, hm⟩).symm, hm⟩

private theorem qf {n : ℕ} (B : Finset (Fin n)) :
    Function.Injective (qd B) := by
  intro f g h
  funext x
  apply Subtype.ext
  let y : q8 B := f x
  have hy : y.val ∈ (qd B f).part x.val :=
    (q4 _ _ _).mpr ((qb B f x).trans (qa B f y).symm)
  rw [h] at hy
  have hg := (q4 (full B g) x.val y.val).mp hy
  rw [qb B g x, qa B g y] at hg
  exact hg.symm

private theorem qg {n : ℕ} (B : Finset (Fin n)) (P : q0 n)
    (hP : Separates B P) : ∃ f, qd B f = P := by
  classical
  have hs (x : Fin n) : ∃ y, P.part x ∩ B = {y} :=
    Finset.card_eq_one.mp (hP _ (P.part_mem.mpr (mem_univ x)))
  choose b hb using hs
  have hbm (x : Fin n) : b x ∈ P.part x ∧ b x ∈ B := by
    apply Finset.mem_inter.mp
    rw [hb]
    exact Finset.mem_singleton_self _
  have hone (x y : Fin n) (hy : y ∈ P.part x) (hyB : y ∈ B) : y = b x := by
    have hm := Finset.mem_inter.mpr ⟨hy, hyB⟩
    rw [hb] at hm
    exact Finset.mem_singleton.mp hm
  have hrel (x y : Fin n) : P.part x = P.part y ↔ b x = b y := by
    constructor
    · intro h
      exact hone y (b x) (h ▸ (hbm x).1) (hbm x).2
    · intro h
      exact P.eq_of_mem_parts (P.part_mem.mpr (mem_univ x)) (P.part_mem.mpr (mem_univ y))
        (hbm x).1 (h.symm ▸ (hbm y).1)
  let f : q9 B := fun x => ⟨b x, (hbm x).2⟩
  have hf (x : Fin n) : full B f x = b x := by
    by_cases hx : x ∈ B
    · rw [qa B f ⟨x, hx⟩]
      exact hone x x (P.mem_part (mem_univ x)) hx
    · exact qb B f ⟨x, hx⟩
  refine ⟨f, le_antisymm ?_ ?_⟩
  · apply (q6 _ _).mpr
    intro x y h
    rw [hf, hf] at h
    exact (hrel x y).mpr h
  · apply q1.mpr
    intro x y h
    apply (q5 (full B f) x y).mpr
    rw [hf, hf]
    exact (hrel x y).mp h

private def qh {n : ℕ} (a b x : Fin n) : Fin n := if x = b then a else x

private theorem qi {n : ℕ} {a b c d : Fin n}
    (h : qh a b c = qh a b d) :
    c = d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  by_cases hc : c = b <;> by_cases hd : d = b <;> simp_all [qh, eq_comm]

private theorem qj {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    qh a b a = qh a b b := by
  simp [qh, hab]

private theorem qk {n : ℕ} (f : Fin n → Fin n) {a b : Fin n}
    (ha : f a = a) (hb : f b = b) (hab : a ≠ b) (Q : q0 n) :
    q3 (qh a b ∘ f) ≤ Q ↔ q3 f ≤ Q ∧ Q.part a = Q.part b := by
  simp only [q6, Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun x y hxy => h x y (congrArg (qh a b) hxy), h a b ?_⟩
    rw [ha, hb]
    exact qj hab
  · rintro ⟨h, hQ⟩ x y hxy
    rcases qi hxy with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h x y he
    · exact (h x a (hx.trans ha.symm)).trans (hQ.trans (h y b (hy.trans hb.symm)).symm)
    · exact (h x b (hx.trans hb.symm)).trans (hQ.symm.trans (h y a (hy.trans ha.symm)).symm)

private theorem ql {n : ℕ} (f : Fin n → Fin n) {a b : Fin n}
    (ha : f a = a) (hb : f b = b) (hab : a ≠ b) :
    q3 f ⋖ q3 (qh a b ∘ f) := by
  have hle : q3 f ≤ q3 (qh a b ∘ f) := by
    apply (q6 _ _).mpr
    intro x y h
    exact (q5 _ _ _).mpr (congrArg (qh a b) h)
  have hnot : ¬ q3 (qh a b ∘ f) ≤ q3 f := by
    intro h
    have he := ((qk f ha hb hab _).mp h).2
    exact hab (ha.symm.trans (((q5 f a b).mp he).trans hb))
  refine ⟨lt_of_le_not_ge hle hnot, ?_⟩
  intro Q hQ hT
  have hAnch : Q.part a = Q.part b := by
    by_contra hne
    apply hQ.not_ge
    apply q1.mpr
    intro x y h
    have hc := (q5 _ x y).mp (q1.mp hT.le x y h)
    have hKeep := (q6 f Q).mp hQ.le
    apply (q5 f x y).mpr
    rcases qi hc with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact he
    · exact False.elim (hne ((hKeep x a (hx.trans ha.symm)).symm.trans
        (h.trans (hKeep y b (hy.trans hb.symm)))))
    · exact False.elim (hne ((hKeep y a (hy.trans ha.symm)).symm.trans
        (h.symm.trans (hKeep x b (hx.trans hb.symm)))))
  exact hT.not_ge ((qk f ha hb hab Q).mpr ⟨hQ.le, hAnch⟩)

private theorem qm {n : ℕ} {B : Finset (Fin n)} (f : q9 B)
    (x : q7 B) (a : q8 B) (hab : a.val ≠ (f x).val) :
    qh a.val (f x).val ∘ full B (Function.update f x a) =
      qh a.val (f x).val ∘ full B f := by
  funext y
  change qh a.val (f x).val (full B (Function.update f x a) y) =
    qh a.val (f x).val (full B f y)
  by_cases hy : y ∈ B
  · rw [qa B (Function.update f x a) ⟨y, hy⟩, qa B f ⟨y, hy⟩]
  · rw [qb B (Function.update f x a) ⟨y, hy⟩, qb B f ⟨y, hy⟩]
    by_cases hyx : (⟨y, hy⟩ : q7 B) = x
    · rw [hyx, Function.update_self]
      exact qj hab
    · rw [Function.update_of_ne hyx]

theorem qn (n : ℕ) (B : Finset (Fin n)) :
    ∃ (t : ℕ) (σ : Fin t → q0 n),
      Function.Injective σ ∧ (∀ P, Separates B P ↔ ∃ i, σ i = P) ∧
      ∀ i k : Fin t, i < k → ∀ τ : q0 n,
        σ i < τ → σ k < τ → ∃ j < k, ∃ χ, σ j ⋖ χ ∧ σ k ⋖ χ ∧ χ ≤ τ := by
  classical
  let : Fintype (Lex (q9 B)) := Fintype.ofEquiv (q9 B) toLex
  let t := Fintype.card (Lex (q9 B))
  let e : Fin t ≃o Lex (q9 B) := Fintype.orderIsoFinOfCardEq _ rfl
  let σ (i : Fin t) := qd B (ofLex (e i))
  refine ⟨t, σ, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (ofLex.injective (qf B hij))
  · intro P
    constructor
    · intro hP
      obtain ⟨f, hf⟩ := qg B P hP
      exact ⟨e.symm (toLex f), by simpa [σ] using hf⟩
    · rintro ⟨i, rfl⟩
      exact qe B _
  · intro i k hik τ hiτ hkτ
    let f := ofLex (e i)
    let g := ofLex (e k)
    have hlex : e i < e k := e.strictMono hik
    obtain ⟨x, -, hx⟩ := hlex
    change f x < g x at hx
    let a := f x
    let b := g x
    have hab : a.val ≠ b.val := fun h => hx.ne (Subtype.ext h)
    let g' : q9 B := Function.update g x a
    let j := e.symm (toLex g')
    have hj : j < k := by
      apply e.lt_iff_lt.mp
      change e (e.symm (toLex g')) < e k
      rw [e.apply_symm_apply]
      exact Pi.toLex_update_lt_self_iff.mpr hx
    have hjg : σ j = qd B g' := by
      simp [σ, j]
    let χ := q3 (qh a.val b.val ∘ full B g)
    have hχ : χ = q3 (qh a.val b.val ∘ full B g') :=
      congrArg q3 (qm g x a hab).symm
    refine ⟨j, hj, χ, ?_, ?_, ?_⟩
    · rw [hjg, hχ]
      exact ql (full B g') (qa B g' a) (qa B g' b) hab
    · exact ql (full B g) (qa B g a) (qa B g b) hab
    · apply (qk (full B g) (qa B g a) (qa B g b) hab τ).mpr
      refine ⟨hkτ.le, ?_⟩
      have hxA := ((q6 (full B f) τ).mp hiτ.le) x.val a.val
        ((qb B f x).trans (qa B f a).symm)
      have hxB := ((q6 (full B g) τ).mp hkτ.le) x.val b.val
        ((qb B g x).trans (qa B g b).symm)
      exact hxA.symm.trans hxB

end

end MO363137

theorem OMA.solution : type_of% @OMA.S_mo_363137.main := by
  intro n B _
  exact MO363137.qn n B
