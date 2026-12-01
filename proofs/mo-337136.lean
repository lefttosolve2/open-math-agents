import OMAStatements.S_mo_337136
import Mathlib

/-!
Proof for MathOverflow 337136.

Write `T` for `torsionIdeal a`. The key observation is `(a) ∩ T = 0`: if `x = r a` and
`e a = a`, `e x = 0`, then `x = r e a = e x = 0`.

(⇒) If `J ≠ 0` in `R/T` misses `(ā)`, pick `b` with `b̄ ∈ J`, `b̄ ≠ 0`. Every `x ∈ (a) ∩ (b)` maps
into `J ∩ (ā) = 0`, so `x ∈ (a) ∩ T = 0`. Hence `(a) ∩ (b) = 0`, so `1 = u + v` with `u a = 0`,
`v b = 0`; then `v a = a` and `v b = 0` put `b` in `T`, a contradiction.

(⇐) If `(a) ∩ (b) = 0` and `b ∉ T`, then `(b̄)` is a nonzero ideal, so it meets `(ā)` in some
`s̄ ā = r̄ b̄ ≠ 0`; with `e a = a`, `e (r b - s a) = 0` we get `s a = e r b ∈ (a) ∩ (b) = 0`,
a contradiction. If `b ∈ T` via `e`, then `1 = (1 - e) + e` with `(1 - e) a = 0` and `e b = 0`.
-/

open OMA.S_mo_337136

namespace OMA.P_mo_337136

theorem mem_T {R : Type*} [CommRing R] (a b : R) :
    b ∈ torsionIdeal a ↔ ∃ s : R, s * a = a ∧ s * b = 0 := Iff.rfl

theorem mem_ann {R : Type*} [CommRing R] (a b : R) : b ∈ ann a ↔ b * a = 0 := Iff.rfl

theorem span_inter_T {R : Type*} [CommRing R] (a x : R) (hx : x ∈ Ideal.span {a})
    (hT : x ∈ torsionIdeal a) : x = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨e, he, hex⟩ := (mem_T a _).1 hT
  calc r * a = r * (e * a) := by rw [he]
    _ = e * (r * a) := by ring
    _ = 0 := hex

theorem top_of_T {R : Type*} [CommRing R] (a b : R) (hb : b ∈ torsionIdeal a) :
    ann a ⊔ ann b = ⊤ := by
  obtain ⟨e, he, heb⟩ := (mem_T a b).1 hb
  rw [eq_top_iff]
  intro z _
  have h1 : (1 - e) ∈ ann a := by rw [mem_ann, sub_mul, one_mul, he, sub_self]
  have h2 : e ∈ ann b := by rw [mem_ann, heb]
  have : (1 : R) ∈ ann a ⊔ ann b := by
    have := Submodule.add_mem_sup h1 h2
    simpa using this
  simpa using Ideal.mul_mem_left _ z this

theorem T_of_top {R : Type*} [CommRing R] (a b : R) (h : ann a ⊔ ann b = ⊤) :
    b ∈ torsionIdeal a := by
  have h1 : (1 : R) ∈ ann a ⊔ ann b := by rw [h]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  rw [mem_ann] at hu hv
  refine ⟨v, ?_, hv⟩
  have : v = 1 - u := by rw [← huv]; ring
  rw [this, sub_mul, one_mul, hu, sub_zero]

theorem final : ∀ (R : Type*) [CommRing R] (a : R),
      (∀ b : R, Disjoint (Ideal.span {a}) (Ideal.span {b}) →
        ann a ⊔ ann b = ⊤) ↔
      ∀ J : Ideal (R ⧸ torsionIdeal a), J ≠ ⊥ →
        ¬ Disjoint J (Ideal.span {Ideal.Quotient.mk (torsionIdeal a) a}) := by
  intro R _ a
  set T := torsionIdeal a
  set π := Ideal.Quotient.mk T
  constructor
  · intro hL J hJ hdis
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdisab : Disjoint (Ideal.span {a}) (Ideal.span {b}) := by
      rw [Submodule.disjoint_def]
      intro x hxa hxb
      apply span_inter_T a x hxa
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [Submodule.disjoint_def] at hdis
      apply hdis
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hxb
        rw [map_mul]
        exact J.mul_mem_left _ hyJ
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hxa
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hbT := T_of_top a b (hL b hdisab)
    exact hy0 (Ideal.Quotient.eq_zero_iff_mem.2 hbT)
  · intro hR b hdis
    by_cases hbT : b ∈ T
    · exact top_of_T a b hbT
    · exfalso
      have hJ : Ideal.span {π b} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]
        exact hbT
      apply hR _ hJ
      rw [Submodule.disjoint_def]
      intro y hyb hya
      obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 hyb
      obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.1 hya
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
      have hdiff : r * b - s * a ∈ T := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul]
        change π r * π b - π s * π a = 0
        rw [hr', hs', sub_self]
      obtain ⟨e, he, hed⟩ := (mem_T a _).1 hdiff
      have hsa : s * a = e * r * b := by
        have : e * (r * b) - e * (s * a) = 0 := by rw [← mul_sub]; exact hed
        calc s * a = s * (e * a) := by rw [he]
          _ = e * (s * a) := by ring
          _ = e * (r * b) := by rw [sub_eq_zero] at this; exact this.symm
          _ = e * r * b := by ring
      have hzero : s * a = 0 := by
        rw [Submodule.disjoint_def] at hdis
        apply hdis
        · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
        · rw [hsa]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      rw [← hs', ← map_mul, hzero, map_zero]

end OMA.P_mo_337136

theorem OMA.solution : type_of% @OMA.S_mo_337136.main :=
  OMA.P_mo_337136.final
