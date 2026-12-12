import OMAStatements.S_mo_243065
import Mathlib

open OMA.S_mo_243065

def OMA.par {n : ℕ} (w : Word n) : ZMod 2 := (w.map (fun i => ((i.val : ℕ) : ZMod 2))).sum

lemma OMA.par_comm {n : ℕ} {x y : Word n} (h : Comm x y) : OMA.par x = OMA.par y := by
  obtain ⟨l, r, i, j, -, rfl, rfl⟩ := h
  simp [OMA.par, List.map_append, List.sum_append]
  ring

lemma OMA.par_triple {n : ℕ} {x y : Word n} (h : Triple x y) : OMA.par y = OMA.par x + 1 := by
  obtain ⟨l, r, i, j, hij, rfl, rfl⟩ := h
  simp [OMA.par, List.map_append, List.sum_append, hij]
  ring

lemma OMA.par_eqv {n : ℕ} {x y : Word n} (h : Relation.EqvGen Comm x y) : OMA.par x = OMA.par y := by
  induction h with
  | rel _ _ h => exact OMA.par_comm h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

def OMA.pv {n : ℕ} {b : Word n} : V b → ZMod 2 :=
  Quotient.lift (fun x : H b => OMA.par x.val) (fun _ _ h => OMA.par_eqv h)

lemma OMA.z2a : ∀ z : ZMod 2, z = z + 1 + 1 := by decide
lemma OMA.z2b : ∀ z : ZMod 2, z = z + 1 → False := by decide
lemma OMA.z2c : ∀ x y z : ZMod 2, x ≠ z + 1 → y = z → y = x := by decide
lemma OMA.z2d : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → y = x := by decide

lemma OMA.pv_edge {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) : OMA.pv v = OMA.pv u + 1 := by
  obtain ⟨x, y, rfl, rfl, h | h⟩ := h
  · exact OMA.par_triple h
  · have := OMA.par_triple h
    show OMA.par y.val = OMA.par x.val + 1
    rw [this]
    exact OMA.z2a _

lemma OMA.P_zero {n : ℕ} {b : Word n} (P : V b → V b → ℝ)
    (hP : ∀ u v, ¬ Edge u v → P u v = 0) (u v : V b) (h : OMA.pv u = OMA.pv v) : P u v = 0 := by
  apply hP
  intro he
  have := OMA.pv_edge he
  rw [h] at this
  exact OMA.z2b _ this

theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  intro n b _ _ P π hP0 hP1 hPE hπ0 hπ1 hπs a t evolve start
  have hsupp : ∀ s : ℕ, ∀ v, OMA.pv v ≠ OMA.pv a + (s : ZMod 2) → (evolve^[s]) start v = 0 := by
    intro s
    induction s with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero, id, start]
      rw [if_neg]
      rintro rfl
      simp at hv
    | succ s ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : OMA.pv u = OMA.pv a + (s : ZMod 2)
      · rw [OMA.P_zero P hPE u v, mul_zero]
        rw [Nat.cast_succ, ← add_assoc] at hv
        exact OMA.z2c _ _ _ hv hu
      · rw [ih u hu, zero_mul]
  have hmass : ∀ s : ℕ, ∑ v, (evolve^[s]) start v = 1 := by
    intro s
    induction s with
    | zero => simp [start]
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      show ∑ v, ∑ u, _ * P u v = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP1, mul_one]
      exact ih
  set c : ZMod 2 := OMA.pv a + (t : ZMod 2) with hc
  set μ := (evolve^[t]) start with hμ
  have hμ0 : ∀ v, ¬ OMA.pv v = c → μ v = 0 := fun v hv => hsupp t v hv
  have hμ1 : ∑ v, μ v = 1 := hmass t
  have hstat : ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), π v
      = ∑ v ∈ Finset.univ.filter (fun v => ¬ OMA.pv v = c), π v := by
    rw [Finset.sum_congr rfl (fun v _ => (hπs v).symm), Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => OMA.pv u = c)]
    have h1 : ∀ u ∈ Finset.univ.filter (fun u => OMA.pv u = c),
        π u * ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), P u v = 0 := by
      intro u hu
      rw [Finset.sum_eq_zero, mul_zero]
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact OMA.P_zero P hPE u v (hu.trans hv.symm)
    have h2 : ∀ u ∈ Finset.univ.filter (fun u => ¬ OMA.pv u = c),
        π u * ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), P u v = π u := by
      intro u hu
      have e := hP1 u
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => OMA.pv v = c)] at e
      have z : ∑ v ∈ Finset.univ.filter (fun v => ¬ OMA.pv v = c), P u v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact OMA.P_zero P hPE u v (OMA.z2d _ _ _ hv hu)
      rw [z, add_zero] at e
      rw [e, mul_one]
    rw [Finset.sum_eq_zero h1, Finset.sum_congr rfl h2, zero_add]
  have hA : ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), μ v = 1 := by
    rw [← hμ1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => OMA.pv v = c) μ]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun v => ¬ OMA.pv v = c)), add_zero]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hμ0 v hv
  have hB : ∑ v ∈ Finset.univ.filter (fun v => ¬ OMA.pv v = c), |μ v - π v|
      = ∑ v ∈ Finset.univ.filter (fun v => ¬ OMA.pv v = c), π v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hμ0 v hv, zero_sub, abs_neg, abs_of_nonneg (hπ0 v)]
  have hAle : ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), (μ v - π v)
      ≤ ∑ v ∈ Finset.univ.filter (fun v => OMA.pv v = c), |μ v - π v| :=
    Finset.sum_le_sum (fun v _ => le_abs_self _)
  rw [Finset.sum_sub_distrib, hA] at hAle
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => OMA.pv v = c)
    (fun v => |μ v - π v|)
  show 1 / 2 ≤ (∑ v, |μ v - π v|) / 2
  rw [← htot, hB]
  linarith
