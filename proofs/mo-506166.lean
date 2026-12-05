import OMAStatements.S_mo_506166
import Mathlib

open OMA.S_mo_506166
open scoped Cardinal

/-- Exponents of the two Laurent variables followed by the two ordinary variables. -/
private abbrev Exponents := ℤ × ℤ × ℕ × ℕ

private def admissible (e : Exponents) : Prop :=
  (e.2.2.1 + e.2.2.2 = 0 → 0 ≤ e.1 ∧ 0 ≤ e.2.1) ∧
  (e.2.2.1 + e.2.2.2 = 1 → 0 ≤ e.1 ∨ 0 ≤ e.2.1)

private def exponents : AddSubmonoid Exponents where
  carrier := {e | admissible e}
  zero_mem' := by simp [admissible]
  add_mem' {a b} ha hb := by
    change admissible a at ha
    change admissible b at hb
    rcases a with ⟨x, y, t, u⟩
    rcases b with ⟨x', y', t', u'⟩
    dsimp [admissible] at *
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := ha.1 (by omega)
      obtain ⟨h3, h4⟩ := hb.1 (by omega)
      omega
    · intro h
      by_cases ht : t + u = 0
      · have := ha.1 ht
        have := hb.2 (by omega)
        omega
      · have := ha.2 (by omega)
        have := hb.1 (by omega)
        omega

private instance : UniqueSums exponents :=
  UniqueSums.of_injective_addHom exponents.subtype.toAddHom Subtype.val_injective inferInstance

private abbrev R := AddMonoidAlgebra (ZMod 2) exponents

private def x : exponents := ⟨(1, 0, 0, 0), by change admissible _; simp [admissible]⟩
private def y : exponents := ⟨(0, 1, 0, 0), by change admissible _; simp [admissible]⟩
private def t : exponents := ⟨(0, 0, 1, 0), by change admissible _; simp [admissible]⟩
private def u : exponents := ⟨(0, 0, 0, 1), by change admissible _; simp [admissible]⟩

private noncomputable def m (a : exponents) : R := AddMonoidAlgebra.single a 1

private theorem m_add (a b : exponents) : m (a + b) = m a * m b := by
  simp [m]

private theorem m_ne_zero (a : exponents) : m a ≠ 0 := by
  simp [m]

private noncomputable abbrev I : Ideal R := Ideal.span {m x}
private noncomputable abbrev J : Ideal R := Ideal.span {m y}

private theorem predecessor (a : exponents) (ha : a ≠ 0) :
    (∃ b : exponents, a = x + b) ∨ (∃ b : exponents, a = y + b) := by
  rcases a with ⟨⟨i, j, k, l⟩, h⟩
  change admissible (i, j, k, l) at h
  dsimp [admissible] at h
  have hn : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0 := by
    by_contra! he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    exact ha rfl
  by_cases hx : (k + l = 0 → 1 ≤ i) ∧ (k + l = 1 → 1 ≤ i ∨ 0 ≤ j)
  · left
    refine ⟨⟨(i - 1, j, k, l), ?_⟩, ?_⟩
    · change admissible _
      dsimp [admissible]
      constructor
      · intro hkl
        have := h.1 hkl
        have := hx.1 hkl
        omega
      · intro hkl
        have := hx.2 hkl
        omega
    · apply Subtype.ext
      change (i, j, k, l) = (1 + (i - 1), 0 + j, 0 + k, 0 + l)
      congr <;> omega
  · right
    refine ⟨⟨(i, j - 1, k, l), ?_⟩, ?_⟩
    · change admissible _
      dsimp [admissible]
      constructor
      · intro hkl
        have := h.1 hkl
        omega
      · intro hkl
        have := h.2 hkl
        omega
    · apply Subtype.ext
      change (i, j, k, l) = (0 + i, 1 + (j - 1), 0 + k, 0 + l)
      congr <;> omega

private theorem upper : #(R ⧸ (I + J)) ≤ 2 := by
  classical
  let q := Ideal.Quotient.mk (I + J)
  let f : ZMod 2 → R ⧸ (I + J) := fun c => q (AddMonoidAlgebra.single 0 c)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp [f]⟩
    | add g h hg hh =>
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hh
      refine ⟨a + b, ?_⟩
      simp only [f, AddMonoidAlgebra.single_add, map_add] at ha hb ⊢
      rw [ha, hb]
    | single a c =>
      by_cases ha : a = 0
      · exact ⟨c, by subst a; rfl⟩
      refine ⟨0, ?_⟩
      simp only [f, AddMonoidAlgebra.single_zero, map_zero]
      symm
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rcases predecessor a ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · apply Ideal.mem_sup_left
        exact Ideal.mem_span_singleton.mpr ⟨AddMonoidAlgebra.single b c, by simp [m]⟩
      · apply Ideal.mem_sup_right
        exact Ideal.mem_span_singleton.mpr ⟨AddMonoidAlgebra.single b c, by simp [m]⟩
  simpa [Cardinal.mk_fintype] using Cardinal.mk_le_of_surjective hf

private theorem witness_mem (a : exponents) (ha : a = t ∨ a = u) : m a ∈ I ⊓ J := by
  let k := a.val.2.2.1
  let l := a.val.2.2.2
  have hkl : k + l = 1 := by rcases ha with rfl | rfl <;> rfl
  constructor
  · apply Ideal.mem_span_singleton.mpr
    refine ⟨m ⟨(-1, 0, k, l), ?_⟩, ?_⟩
    · change admissible _
      simp [admissible, hkl]
    · rw [← m_add]
      rcases ha with rfl | rfl <;> rfl
  · apply Ideal.mem_span_singleton.mpr
    refine ⟨m ⟨(0, -1, k, l), ?_⟩, ?_⟩
    · change admissible _
      simp [admissible, hkl]
    · rw [← m_add]
      rcases ha with rfl | rfl <;> rfl

private theorem excluded (a : exponents) (ha : a = t ∨ a = u) :
    ¬ ∃ b : exponents, x + y + b = a := by
  rintro ⟨⟨⟨i, j, k, l⟩, hb⟩, e⟩
  change admissible (i, j, k, l) at hb
  dsimp [admissible] at hb
  rcases ha with rfl | rfl
  all_goals
    have h := congrArg Subtype.val e
    change ((1 + 0) + i, (0 + 1) + j, (0 + 0) + k, (0 + 0) + l) = _ at h
    simp [t, u] at h
    have := hb.2 (by omega)
    omega

private theorem coeff_vanishes (a : exponents) (ha : a = t ∨ a = u) {p : R}
    (hp : p ∈ I * J) : p.coeff a = 0 := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  rw [← m_add]
  exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _
    (fun b h => excluded a ha ⟨b, h⟩)

private theorem t_ne_u : t ≠ u := by
  intro h
  have h' := congrArg (fun e : exponents => e.val.2.2.1) h
  change (1 : ℕ) = 0 at h'
  omega

private noncomputable def witness (i : Fin 3) : R :=
  if i = 0 then 0 else if i = 1 then m t else m u

private theorem lower : 3 ≤ #(intersectionQuotient I J) := by
  classical
  let f (i : Fin 3) : intersectionQuotient I J := ⟨Ideal.Quotient.mk (I * J) (witness i), by
    refine ⟨witness i, ?_, rfl⟩
    fin_cases i
    · simp [witness]
    · simpa [witness] using witness_mem t (.inl rfl)
    · simpa [witness] using witness_mem u (.inr rfl)⟩
  have hf : Function.Injective f := by
    intro i j h
    have hm : witness i - witness j ∈ I * J :=
      (Ideal.Quotient.eq (I := I * J)).mp (congrArg Subtype.val h)
    have ht := coeff_vanishes t (.inl rfl) hm
    have hu := coeff_vanishes u (.inr rfl) hm
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | solve | simp [witness, m, t_ne_u] at ht
      | solve | simp [witness, m] at hu
  simpa using Cardinal.mk_le_of_injective hf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  have hle := h R (m x) (m y) (m_ne_zero x) (m_ne_zero y)
  exact (by norm_num : ¬ ((3 : Cardinal) ≤ 2)) (lower.trans (hle.trans upper))
