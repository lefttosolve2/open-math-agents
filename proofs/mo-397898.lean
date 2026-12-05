import OMAStatements.S_mo_397898
import Mathlib

open Polynomial OMA.S_mo_397898

def OMA.ev {K : Type*} [Field K] (x : K) : List K → K
  | [] => 1
  | b :: bs => OMA.ev x bs * x + b

noncomputable def OMA.poly {K : Type*} [Field K] : List K → K[X]
  | [] => 1
  | b :: bs => OMA.poly bs * X + C b

lemma OMA.t1 {K : Type*} [Field K] (t x w : K) :
    triple (on (K := K)) (Pt.aff 0 0) (Pt.aff 1 t) (Pt.aff x w) ↔ w = t * x := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    cases l with
    | graph m c =>
      simp only [on] at h1 h2 h3
      have hc : c = 0 := by simpa using h1.symm
      subst hc
      have hm : m = t := by simpa using h2.symm
      subst hm
      simpa using h3
    | vert c =>
      simp only [on] at h1 h2
      exact absurd (h1.trans h2.symm) zero_ne_one
    | infinity => exact h1.elim
  · rintro rfl
    exact ⟨Ln.graph t 0, by simp [on], by simp [on], by simp [on]⟩

lemma OMA.t2 {K : Type*} [Field K] (b w v : K) :
    triple (on (K := K)) (Pt.dir 1) (Pt.aff 0 b) (Pt.aff w v) ↔ v = w + b := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    cases l with
    | graph m c =>
      simp only [on] at h1 h2 h3
      subst h1
      have hc : c = b := by simpa using h2.symm
      subst hc
      simpa using h3
    | vert c => exact h1.elim
    | infinity => exact h2.elim
  · rintro rfl
    exact ⟨Ln.graph 1 b, by simp [on], by simp [on], by simp [on]⟩

lemma OMA.steps_iff {K : Type*} [Field K] (x : K) (l : List K) (v : K) :
    steps (on (K := K)) Pt.aff (Pt.dir 1) 0 1 x l v ↔ v = OMA.ev x l := by
  induction l generalizing v with
  | nil => simp [steps, OMA.ev]
  | cons b bs ih =>
    simp only [steps, OMA.ev, ih, OMA.t1, OMA.t2]
    constructor
    · rintro ⟨t, w, rfl, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, _, rfl, rfl, rfl⟩

lemma OMA.eval_poly {K : Type*} [Field K] (x : K) (l : List K) :
    (OMA.poly l).eval x = OMA.ev x l := by
  induction l with
  | nil => simp [OMA.poly, OMA.ev]
  | cons b bs ih => simp [OMA.poly, OMA.ev, ih]

lemma OMA.deg_poly {K : Type*} [Field K] (l : List K) :
    (OMA.poly l).degree = (l.length : WithBot ℕ) := by
  induction l with
  | nil => simp [OMA.poly]
  | cons b bs ih =>
    have h1 : (OMA.poly bs * X).degree = ((bs.length + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul_X, ih]
      rfl
    have h2 : 0 < (OMA.poly bs * X).degree := by
      rw [h1]
      exact_mod_cast Nat.succ_pos _
    simp only [OMA.poly, List.length_cons]
    rw [degree_add_C h2, h1]

lemma OMA.exists_list {K : Type*} [Field K] : ∀ (n : ℕ) (p : K[X]), p.Monic →
    p.natDegree = n → ∃ l : List K, l.length = n ∧ OMA.poly l = p := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    exact ⟨[], rfl, (Polynomial.eq_one_of_monic_natDegree_zero hp hn).symm⟩
  | succ n ih =>
    intro p hp hn
    have hq : p.divX.natDegree = n := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hn]
      rfl
    have hqm : p.divX.Monic := by
      show p.divX.coeff p.divX.natDegree = 1
      rw [hq, coeff_divX, ← hn]
      exact hp
    obtain ⟨l, hl, hpl⟩ := ih p.divX hqm hq
    exact ⟨p.coeff 0 :: l, by simp [hl], by rw [OMA.poly, hpl, divX_mul_X_add]⟩

theorem OMA.solution : type_of% @OMA.S_mo_397898.main := by
  intro K _
  have key : test (on (K := K)) Pt.aff (Pt.dir 1) 0 1 ↔
      ∀ (b : K) (bs : List K), ∃ x, (OMA.poly (b :: bs)).eval x = 0 := by
    unfold test
    refine forall_congr' fun b => forall_congr' fun bs => exists_congr fun x => ?_
    rw [OMA.steps_iff, OMA.eval_poly, eq_comm]
  rw [key]
  constructor
  · intro h b bs
    exact IsAlgClosed.exists_root _
      (by rw [OMA.deg_poly]; exact_mod_cast (Nat.succ_ne_zero bs.length))
  · intro h
    refine IsAlgClosed.of_exists_root K fun p hp hirr => ?_
    obtain ⟨l, hl, rfl⟩ := OMA.exists_list p.natDegree p hp rfl
    cases l with
    | nil => exact absurd hirr (by simp [OMA.poly])
    | cons b bs => exact h b bs
