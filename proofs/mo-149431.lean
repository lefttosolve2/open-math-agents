import OMAStatements.S_mo_149431
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MO149431Aux

open Polynomial Set Filter Topology
open OMA.S_mo_149431 (I)

private lemma poly_exists_eval_ne_zero_Ioo {P : ℝ[X]} (hP : P ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, P.eval t ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : Ioo a b ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h t ht
  exact (Set.Ioo_infinite hab) ((P.roots.toFinset.finite_toSet).subset hsub)

private lemma poly_exists_max_abs_I (P : ℝ[X]) :
    ∃ c : I, ∀ t : I, |P.eval (t : ℝ)| ≤ |P.eval (c : ℝ)| := by
  have hne : (I : Set ℝ).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hcont : ContinuousOn (fun x : ℝ => |P.eval x|) I :=
    (P.continuous.abs).continuousOn
  obtain ⟨c, hcI, hcmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  exact ⟨⟨c, hcI⟩, fun t => hcmax t.2⟩

private lemma poly_exists_upper_bound_I (P : ℝ[X]) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : I, |P.eval (t : ℝ)| ≤ B := by
  obtain ⟨c, hc⟩ := poly_exists_max_abs_I P
  refine ⟨max 1 |P.eval (c : ℝ)|, le_max_left _ _, fun t => (hc t).trans (le_max_right _ _)⟩

private lemma poly_eq_zero_of_roots_fin {P : ℝ[X]} {n : ℕ} (x : Fin (n + 1) → I)
    (hx : Function.Injective x) (hdeg : P.natDegree ≤ n)
    (hzero : ∀ j : Fin (n + 1), P.eval (x j : ℝ) = 0) : P = 0 := by
  by_contra hP
  let f : Fin (n + 1) → ℝ := fun j => (x j : ℝ)
  have hf : Function.Injective f := Subtype.val_injective.comp hx
  let s : Finset ℝ := Finset.univ.image f
  have hscard : s.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hsub : s ⊆ P.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hzero j
  have hle1 : s.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

private noncomputable def omegaPoly {k : ℕ} (x : Fin (k + 1) → I) : ℝ[X] :=
  ∏ j : Fin (k + 1), (X - C (x j : ℝ))

private lemma omegaPoly_eval {k : ℕ} (x : Fin (k + 1) → I) (t : ℝ) :
    (omegaPoly x).eval t = ∏ j : Fin (k + 1), (t - (x j : ℝ)) := by
  simp [omegaPoly, Polynomial.eval_prod]

private lemma omegaPoly_eval_eq_zero {k : ℕ} (x : Fin (k + 1) → I) (j : Fin (k + 1)) :
    (omegaPoly x).eval (x j : ℝ) = 0 := by
  rw [omegaPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)

private lemma omegaPoly_eval_ne_zero {k : ℕ} (x : Fin (k + 1) → I) {t : ℝ}
    (ht : ∀ j : Fin (k + 1), (x j : ℝ) ≠ t) : (omegaPoly x).eval t ≠ 0 := by
  rw [omegaPoly_eval]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  exact sub_ne_zero.mpr (ht j).symm

private lemma omegaPoly_ne_zero {k : ℕ} (x : Fin (k + 1) → I) : omegaPoly x ≠ 0 := by
  unfold omegaPoly
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _

private lemma omegaPoly_natDegree_le {k : ℕ} (x : Fin (k + 1) → I) :
    (omegaPoly x).natDegree ≤ k + 1 := by
  unfold omegaPoly
  calc
    (∏ j : Fin (k + 1), (X - C (x j : ℝ))).natDegree
      ≤ ∑ j : Fin (k + 1), (X - C (x j : ℝ)).natDegree := Polynomial.natDegree_prod_le _ _
    _ = ∑ _j : Fin (k + 1), 1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Polynomial.natDegree_X_sub_C _
    _ = k + 1 := by simp

private structure GreedyRun (P : ℝ[X]) (k₀ : ℕ)
    (x₀ : Fin (k₀ + 1) → I) (p₀ : Fin (k₀ + 1) → ℝ[X]) where
  k : ℕ
  hk : k₀ ≤ k
  x : Fin (k + 1) → I
  p : Fin (k + 1) → ℝ[X]
  x_ext : ∀ j : Fin (k₀ + 1), x ⟨j.1, by omega⟩ = x₀ j
  p_ext : ∀ j : Fin (k₀ + 1), p ⟨j.1, by omega⟩ = p₀ j
  inj : Function.Injective x
  deg : ∀ j : Fin (k + 1), (p j).natDegree ≤ j.1
  interp : ∀ j : Fin (k + 1), ∀ i : Fin (k + 1), i.1 ≤ j.1 →
    (p j).eval (x i : ℝ) = P.eval (x i : ℝ)
  greedy : ∀ (j : ℕ), k₀ ≤ j → ∀ (hj2 : j < k),
    ∀ t : I, |P.eval (t : ℝ) - (p ⟨j, by omega⟩).eval (t : ℝ)| ≤
      |P.eval (x ⟨j + 1, by omega⟩ : ℝ) - (p ⟨j, by omega⟩).eval (x ⟨j + 1, by omega⟩ : ℝ)|
  pos_err : ∀ (j : ℕ), k₀ ≤ j → ∀ (hj2 : j < k),
    0 < |P.eval (x ⟨j + 1, by omega⟩ : ℝ) - (p ⟨j, by omega⟩).eval (x ⟨j + 1, by omega⟩ : ℝ)|
  newton : ∀ (j : ℕ), k₀ ≤ j → ∀ (hj2 : j < k),
    let E := P - p ⟨j, by omega⟩
    let ω := ∏ i : Fin (j + 1), (X - C (x ⟨i.1, by omega⟩ : ℝ))
    p ⟨j + 1, by omega⟩ =
      p ⟨j, by omega⟩ + C (E.eval (x ⟨j + 1, by omega⟩ : ℝ) / ω.eval (x ⟨j + 1, by omega⟩ : ℝ)) * ω

private lemma greedyStep {P : ℝ[X]} {k₀ : ℕ}
    {x₀ : Fin (k₀ + 1) → I} {p₀ : Fin (k₀ + 1) → ℝ[X]}
    (g : GreedyRun P k₀ x₀ p₀)
    (hne : P ≠ g.p (Fin.last g.k)) :
    ∃ g' : GreedyRun P k₀ x₀ p₀, g'.k = g.k + 1 := by
  let E : ℝ[X] := P - g.p (Fin.last g.k)
  have hEne : E ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨c, hcmax⟩ := poly_exists_max_abs_I E
  have hEpos : 0 < |E.eval (c : ℝ)| := by
    obtain ⟨t0, ht0Ioo, ht0ne⟩ := poly_exists_eval_ne_zero_Ioo hEne (a := -1) (b := 1) (by norm_num)
    have ht0I : t0 ∈ I := ⟨le_of_lt ht0Ioo.1, le_of_lt ht0Ioo.2⟩
    have hpos0 : 0 < |E.eval t0| := abs_pos.mpr ht0ne
    exact lt_of_lt_of_le hpos0 (hcmax ⟨t0, ht0I⟩)
  have hc_fresh : ∀ j : Fin (g.k + 1), g.x j ≠ c := by
    intro j hj
    have hzero : E.eval (g.x j : ℝ) = 0 := by
      simp only [E, Polynomial.eval_sub]
      rw [g.interp (Fin.last g.k) j (Nat.le_of_lt_succ j.2), sub_self]
    rw [hj] at hzero
    rw [hzero, abs_zero] at hEpos
    exact lt_irrefl _ hEpos
  let ω : ℝ[X] := omegaPoly g.x
  have hωne : ω.eval (c : ℝ) ≠ 0 :=
    omegaPoly_eval_ne_zero g.x fun j hj => hc_fresh j (Subtype.ext hj)
  let pnew : ℝ[X] := g.p (Fin.last g.k) + C (E.eval (c : ℝ) / ω.eval (c : ℝ)) * ω
  let x' : Fin (g.k + 2) → I := fun i => if h : i.1 < g.k + 1 then g.x ⟨i.1, h⟩ else c
  let p' : Fin (g.k + 2) → ℝ[X] := fun i => if h : i.1 < g.k + 1 then g.p ⟨i.1, h⟩ else pnew
  have hx'_cast : ∀ j : Fin (g.k + 1), x' ⟨j.1, by omega⟩ = g.x j := fun j => by
    dsimp only [x']
    rw [dif_pos j.2]
  have hp'_cast : ∀ j : Fin (g.k + 1), p' ⟨j.1, by omega⟩ = g.p j := fun j => by
    dsimp only [p']
    rw [dif_pos j.2]
  have hx'_last : x' ⟨g.k + 1, by omega⟩ = c := by simp [x']
  have hp'_last : p' ⟨g.k + 1, by omega⟩ = pnew := by simp [p']
  refine ⟨{
    k := g.k + 1
    hk := by have := g.hk; omega
    x := x'
    p := p'
    x_ext := fun j => by
      have hgk := g.hk
      have := hx'_cast ⟨j.1, by omega⟩
      simpa [g.x_ext j] using this
    p_ext := fun j => by
      have hgk := g.hk
      have := hp'_cast ⟨j.1, by omega⟩
      simpa [g.p_ext j] using this
    inj := by
      intro a b hab
      by_cases ha : a.1 < g.k + 1 <;> by_cases hb : b.1 < g.k + 1
      · have ha' : x' a = g.x ⟨a.1, ha⟩ := hx'_cast ⟨a.1, ha⟩
        have hb' : x' b = g.x ⟨b.1, hb⟩ := hx'_cast ⟨b.1, hb⟩
        rw [ha', hb'] at hab
        have hEq := g.inj hab
        have hval : a.1 = b.1 := congrArg (fun u : Fin (g.k + 1) => u.1) hEq
        exact Fin.ext hval
      · have hbe : b = ⟨g.k + 1, by omega⟩ := Fin.ext (by simp; omega)
        have ha' : x' a = g.x ⟨a.1, ha⟩ := hx'_cast ⟨a.1, ha⟩
        rw [ha', hbe, hx'_last] at hab
        exact False.elim (hc_fresh ⟨a.1, ha⟩ hab)
      · have hae : a = ⟨g.k + 1, by omega⟩ := Fin.ext (by simp; omega)
        have hb' : x' b = g.x ⟨b.1, hb⟩ := hx'_cast ⟨b.1, hb⟩
        rw [hae, hx'_last, hb'] at hab
        exact False.elim (hc_fresh ⟨b.1, hb⟩ hab.symm)
      · exact Fin.ext (by omega)
    deg := by
      intro j
      by_cases hj : j.1 < g.k + 1
      · have hj' : p' j = g.p ⟨j.1, hj⟩ := hp'_cast ⟨j.1, hj⟩
        rw [hj']
        exact g.deg ⟨j.1, hj⟩
      · have hje : j = ⟨g.k + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hje, hp'_last]
        have h1 : (g.p (Fin.last g.k)).natDegree ≤ g.k + 1 :=
          (g.deg (Fin.last g.k)).trans (Nat.le_succ _)
        have h2 : (C (E.eval (c : ℝ) / ω.eval (c : ℝ)) * ω).natDegree ≤ g.k + 1 := by
          calc
            (C (E.eval (c : ℝ) / ω.eval (c : ℝ)) * ω).natDegree
              ≤ (C (E.eval (c : ℝ) / ω.eval (c : ℝ))).natDegree + ω.natDegree :=
                Polynomial.natDegree_mul_le
            _ = ω.natDegree := by simp
            _ ≤ g.k + 1 := omegaPoly_natDegree_le g.x
        exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    interp := by
      intro j i hij
      by_cases hj : j.1 < g.k + 1
      · have hi : i.1 < g.k + 1 := by omega
        have hj' : p' j = g.p ⟨j.1, hj⟩ := hp'_cast ⟨j.1, hj⟩
        have hi' : x' i = g.x ⟨i.1, hi⟩ := hx'_cast ⟨i.1, hi⟩
        rw [hj', hi']
        exact g.interp ⟨j.1, hj⟩ ⟨i.1, hi⟩ hij
      · have hje : j = ⟨g.k + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hje, hp'_last]
        by_cases hi : i.1 < g.k + 1
        · have hi' : x' i = g.x ⟨i.1, hi⟩ := hx'_cast ⟨i.1, hi⟩
          rw [hi']
          simp only [pnew, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          rw [omegaPoly_eval_eq_zero g.x ⟨i.1, hi⟩, mul_zero, add_zero]
          exact g.interp (Fin.last g.k) ⟨i.1, hi⟩ (Nat.le_of_lt_succ hi)
        · have hie : i = ⟨g.k + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hie, hx'_last]
          simp only [pnew, E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub]
          field_simp [hωne]
          ring
    greedy := by
      intro j hj1 hj2 t
      by_cases hj : j < g.k
      · have hpj : p' ⟨j, by omega⟩ = g.p ⟨j, by omega⟩ := hp'_cast ⟨j, by omega⟩
        have hxj1 : x' ⟨j + 1, by omega⟩ = g.x ⟨j + 1, by omega⟩ := hx'_cast ⟨j + 1, by omega⟩
        rw [hpj, hxj1]
        exact g.greedy j hj1 hj t
      · have hje : j = g.k := by omega
        subst hje
        have hpj : p' ⟨g.k, by omega⟩ = g.p (Fin.last g.k) := hp'_cast (Fin.last g.k)
        rw [hpj, hx'_last]
        simpa [E, Polynomial.eval_sub] using hcmax t
    pos_err := by
      intro j hj1 hj2
      by_cases hj : j < g.k
      · have hpj : p' ⟨j, by omega⟩ = g.p ⟨j, by omega⟩ := hp'_cast ⟨j, by omega⟩
        have hxj1 : x' ⟨j + 1, by omega⟩ = g.x ⟨j + 1, by omega⟩ := hx'_cast ⟨j + 1, by omega⟩
        rw [hpj, hxj1]
        exact g.pos_err j hj1 hj
      · have hje : j = g.k := by omega
        subst hje
        have hpj : p' ⟨g.k, by omega⟩ = g.p (Fin.last g.k) := hp'_cast (Fin.last g.k)
        rw [hpj, hx'_last]
        simpa [E, Polynomial.eval_sub] using hEpos
    newton := by
      intro j hj1 hj2
      by_cases hj : j < g.k
      · have hpj : p' ⟨j, by omega⟩ = g.p ⟨j, by omega⟩ := hp'_cast ⟨j, by omega⟩
        have hpj1 : p' ⟨j + 1, by omega⟩ = g.p ⟨j + 1, by omega⟩ := hp'_cast ⟨j + 1, by omega⟩
        have hxj1 : x' ⟨j + 1, by omega⟩ = g.x ⟨j + 1, by omega⟩ := hx'_cast ⟨j + 1, by omega⟩
        have hωeq :
            (∏ i : Fin (j + 1), (X - C (x' ⟨i.1, by omega⟩ : ℝ))) =
            (∏ i : Fin (j + 1), (X - C (g.x ⟨i.1, by omega⟩ : ℝ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hxi : x' ⟨i.1, by omega⟩ = g.x ⟨i.1, by omega⟩ := hx'_cast ⟨i.1, by omega⟩
          rw [hxi]
        dsimp only
        rw [hpj, hpj1, hxj1, hωeq]
        exact g.newton j hj1 hj
      · have hje : j = g.k := by omega
        subst hje
        have hpj : p' ⟨g.k, by omega⟩ = g.p (Fin.last g.k) := hp'_cast (Fin.last g.k)
        have hωeq :
            (∏ i : Fin (g.k + 1), (X - C (x' ⟨i.1, by omega⟩ : ℝ))) = ω := by
          unfold ω omegaPoly
          refine Finset.prod_congr rfl fun i _ => ?_
          have hxi : x' ⟨i.1, by omega⟩ = g.x i := hx'_cast i
          rw [hxi]
        dsimp only
        rw [hp'_last, hpj, hx'_last, hωeq]
  }, rfl⟩

private lemma greedyFinishAux {P : ℝ[X]} {k₀ : ℕ}
    {x₀ : Fin (k₀ + 1) → I} {p₀ : Fin (k₀ + 1) → ℝ[X]} :
    ∀ n : ℕ, ∀ g : GreedyRun P k₀ x₀ p₀, P.natDegree - g.k ≤ n →
      ∃ g_end : GreedyRun P k₀ x₀ p₀, g_end.p (Fin.last g_end.k) = P
  | 0, g, hn => by
      by_cases hdone : P = g.p (Fin.last g.k)
      · exact ⟨g, hdone.symm⟩
      · exfalso
        have hdegP : P.natDegree ≤ g.k := by omega
        have hdegE : (P - g.p (Fin.last g.k)).natDegree ≤ g.k :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hdegP (g.deg (Fin.last g.k)))
        have hzero : ∀ i : Fin (g.k + 1), (P - g.p (Fin.last g.k)).eval (g.x i : ℝ) = 0 := by
          intro i
          simp only [Polynomial.eval_sub]
          rw [g.interp (Fin.last g.k) i (Nat.le_of_lt_succ i.2), sub_self]
        exact hdone (sub_eq_zero.mp (poly_eq_zero_of_roots_fin g.x g.inj hdegE hzero))
  | n + 1, g, hn => by
      by_cases hdone : P = g.p (Fin.last g.k)
      · exact ⟨g, hdone.symm⟩
      · have hlt : g.k < P.natDegree := by
          by_contra hge
          have hdegP : P.natDegree ≤ g.k := by omega
          have hdegE : (P - g.p (Fin.last g.k)).natDegree ≤ g.k :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hdegP (g.deg (Fin.last g.k)))
          have hzero : ∀ i : Fin (g.k + 1), (P - g.p (Fin.last g.k)).eval (g.x i : ℝ) = 0 := by
            intro i
            simp only [Polynomial.eval_sub]
            rw [g.interp (Fin.last g.k) i (Nat.le_of_lt_succ i.2), sub_self]
          exact hdone (sub_eq_zero.mp (poly_eq_zero_of_roots_fin g.x g.inj hdegE hzero))
        obtain ⟨g', hgk⟩ := greedyStep g hdone
        exact greedyFinishAux n g' (by omega)

private lemma greedyFinish {P : ℝ[X]} {k₀ : ℕ}
    {x₀ : Fin (k₀ + 1) → I} {p₀ : Fin (k₀ + 1) → ℝ[X]}
    (hinj : Function.Injective x₀)
    (hdeg : ∀ j : Fin (k₀ + 1), (p₀ j).natDegree ≤ j.1)
    (hinterp : ∀ j : Fin (k₀ + 1), ∀ i : Fin (k₀ + 1), i.1 ≤ j.1 →
      (p₀ j).eval (x₀ i : ℝ) = P.eval (x₀ i : ℝ)) :
    ∃ g : GreedyRun P k₀ x₀ p₀, g.p (Fin.last g.k) = P := by
  let g0 : GreedyRun P k₀ x₀ p₀ := {
    k := k₀
    hk := le_rfl
    x := x₀
    p := p₀
    x_ext := fun _ => rfl
    p_ext := fun _ => rfl
    inj := hinj
    deg := hdeg
    interp := hinterp
    greedy := fun _ h1 h2 => False.elim (by omega)
    pos_err := fun _ h1 h2 => False.elim (by omega)
    newton := fun _ h1 h2 => False.elim (by omega)
  }
  exact greedyFinishAux (P.natDegree - k₀) g0 le_rfl

private lemma quad_lock_ineq {M q : ℝ} (hM : 0 < M) :
    |q| + (1 / (2 * M)) * (M ^ 2 - q ^ 2) ≤ M := by
  have hsq : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
  have h2M : 0 < 2 * M := by linarith
  have hmul : (2 * M) * (1 / (2 * M)) = 1 := by field_simp
  have hdiff : (2 * M) * (|q| + (1 / (2 * M)) * (M ^ 2 - q ^ 2)) ≤ (2 * M) * M := by
    have hsqnn : 0 ≤ (M - |q|) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

private lemma buildNextWeight {P₁ W_m : ℝ[X]} {k₀ : ℕ}
    {x₀ : Fin (k₀ + 1) → I} {p₀ : Fin (k₀ + 1) → ℝ[X]}
    (g : GreedyRun P₁ k₀ x₀ p₀)
    (hWne : W_m ≠ 0) (hWnn : ∀ t : I, 0 ≤ W_m.eval (t : ℝ))
    {α_m : ℝ} (hαm : 0 < α_m) :
    ∃ (W₁ : ℝ[X]) (α₁ : ℝ),
      W₁ ≠ 0 ∧ 0 < α₁ ∧
      (∀ t : I, 0 ≤ W₁.eval (t : ℝ)) ∧
      (∀ i : Fin (g.k + 1), W₁.eval (g.x i : ℝ) = 0) ∧
      (∀ t : I, α₁ * W₁.eval (t : ℝ) ≤ (α_m / 2) * W_m.eval (t : ℝ)) ∧
      (∀ (j : ℕ), k₀ ≤ j → ∀ (hj2 : j < g.k) (t : I),
        |P₁.eval (t : ℝ) - (g.p ⟨j, by omega⟩).eval (t : ℝ)| + α₁ * W₁.eval (t : ℝ) ≤
          |P₁.eval (g.x ⟨j + 1, by omega⟩ : ℝ) - (g.p ⟨j, by omega⟩).eval (g.x ⟨j + 1, by omega⟩ : ℝ)|) := by
  let V_nodes : ℝ[X] := ∏ i : Fin (g.k + 1), (X - C (g.x i : ℝ)) ^ 2
  have hVnodes_ne : V_nodes ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hVnodes_nn : ∀ t : I, 0 ≤ V_nodes.eval (t : ℝ) := by
    intro t
    simp only [V_nodes, Polynomial.eval_prod]
    exact Finset.prod_nonneg fun i _ => by simp only [Polynomial.eval_pow]; exact sq_nonneg _
  have hVnodes_zero : ∀ i : Fin (g.k + 1), V_nodes.eval (g.x i : ℝ) = 0 := by
    intro i
    simp only [V_nodes, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let newSteps : Finset (Fin g.k) := Finset.univ.filter (fun j : Fin g.k => k₀ ≤ j.1)
  let E : Fin g.k → ℝ[X] := fun j => P₁ - g.p ⟨j.1, by omega⟩
  let M : Fin g.k → ℝ := fun j => |(E j).eval (g.x ⟨j.1 + 1, by omega⟩ : ℝ)|
  let F : Fin g.k → ℝ[X] := fun j => C (M j ^ 2) - (E j) ^ 2
  have hMpos : ∀ j ∈ newSteps, 0 < M j := by
    intro j hj
    have hj1 : k₀ ≤ j.1 := (Finset.mem_filter.mp hj).2
    simpa [M, E, Polynomial.eval_sub] using g.pos_err j.1 hj1 j.2
  have hE_le_M : ∀ j ∈ newSteps, ∀ t : I, |(E j).eval (t : ℝ)| ≤ M j := by
    intro j hj t
    have hj1 : k₀ ≤ j.1 := (Finset.mem_filter.mp hj).2
    simpa [M, E, Polynomial.eval_sub] using g.greedy j.1 hj1 j.2 t
  have hF_nn : ∀ j ∈ newSteps, ∀ t : I, 0 ≤ (F j).eval (t : ℝ) := by
    intro j hj t
    simp only [F, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow]
    have hle : |(E j).eval (t : ℝ)| ≤ M j := hE_le_M j hj t
    have hsq : ((E j).eval (t : ℝ)) ^ 2 ≤ (M j) ^ 2 := by
      rw [← sq_abs ((E j).eval (t : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    linarith
  have hF_ne : ∀ j ∈ newSteps, F j ≠ 0 := by
    intro j hj hzero
    have hEval0 : (E j).eval (g.x 0 : ℝ) = 0 := by
      simp only [E, Polynomial.eval_sub]
      rw [g.interp ⟨j.1, by omega⟩ 0 (Nat.zero_le _), sub_self]
    have hFeval : (F j).eval (g.x 0 : ℝ) = (M j) ^ 2 := by
      simp only [F, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, hEval0]
      ring
    rw [hzero, Polynomial.eval_zero] at hFeval
    have hpos : 0 < (M j) ^ 2 := sq_pos_of_pos (hMpos j hj)
    linarith
  let V_lock : ℝ[X] := ∏ j ∈ newSteps, F j
  have hVlock_ne : V_lock ≠ 0 := Finset.prod_ne_zero_iff.mpr hF_ne
  have hVlock_nn : ∀ t : I, 0 ≤ V_lock.eval (t : ℝ) := by
    intro t
    simp only [V_lock, Polynomial.eval_prod]
    exact Finset.prod_nonneg fun j hj => hF_nn j hj t
  let U₁ : ℝ[X] := V_nodes * V_lock
  let W₁ : ℝ[X] := W_m * U₁
  have hW₁_ne : W₁ ≠ 0 := mul_ne_zero hWne (mul_ne_zero hVnodes_ne hVlock_ne)
  have hU₁_nn : ∀ t : I, 0 ≤ U₁.eval (t : ℝ) := fun t => by
    simp only [U₁, Polynomial.eval_mul]
    exact mul_nonneg (hVnodes_nn t) (hVlock_nn t)
  have hW₁_nn : ∀ t : I, 0 ≤ W₁.eval (t : ℝ) := fun t => by
    simp only [W₁, Polynomial.eval_mul]
    exact mul_nonneg (hWnn t) (hU₁_nn t)
  have hW₁_zero : ∀ i : Fin (g.k + 1), W₁.eval (g.x i : ℝ) = 0 := fun i => by
    simp [W₁, U₁, hVnodes_zero i]
  obtain ⟨B_U, hBU1, hBU⟩ := poly_exists_upper_bound_I U₁
  let Rest : Fin g.k → ℝ[X] := fun j => W_m * V_nodes * (∏ i ∈ newSteps.erase j, F i)
  have hRest_nn : ∀ j ∈ newSteps, ∀ t : I, 0 ≤ (Rest j).eval (t : ℝ) := by
    intro j _ t
    simp only [Rest, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_nonneg (mul_nonneg (hWnn t) (hVnodes_nn t)) ?_
    exact Finset.prod_nonneg fun i hi => hF_nn i (Finset.mem_of_mem_erase hi) t
  let B : Fin g.k → ℝ := fun j => Classical.choose (poly_exists_upper_bound_I (Rest j))
  have hB1 : ∀ j : Fin g.k, 1 ≤ B j :=
    fun j => (Classical.choose_spec (poly_exists_upper_bound_I (Rest j))).1
  have hB_le : ∀ j : Fin g.k, ∀ t : I, |(Rest j).eval (t : ℝ)| ≤ B j :=
    fun j => (Classical.choose_spec (poly_exists_upper_bound_I (Rest j))).2
  let D : ℝ := (2 * B_U / α_m) + ∑ j ∈ newSteps, (2 * M j * B j)
  have hterm_nn : ∀ j ∈ newSteps, 0 ≤ 2 * M j * B j := by
    intro j hj
    have hM := le_of_lt (hMpos j hj)
    have hBj : 0 ≤ B j := le_trans (by norm_num) (hB1 j)
    positivity
  have hsum_nn : 0 ≤ ∑ j ∈ newSteps, (2 * M j * B j) := Finset.sum_nonneg hterm_nn
  have hBU_term_pos : 0 < 2 * B_U / α_m := by positivity
  have hDpos : 0 < D := by dsimp [D]; linarith
  let α₁ : ℝ := 1 / D
  have hα₁ : 0 < α₁ := one_div_pos.mpr hDpos
  refine ⟨W₁, α₁, hW₁_ne, hα₁, hW₁_nn, hW₁_zero, ?_, ?_⟩
  · intro t
    have hUle : U₁.eval (t : ℝ) ≤ B_U := (le_abs_self _).trans (hBU t)
    have hαU : α₁ * U₁.eval (t : ℝ) ≤ α_m / 2 := by
      have hDge : 2 * B_U / α_m ≤ D := by dsimp [D]; linarith
      have hαle : α₁ ≤ α_m / (2 * B_U) := by
        dsimp [α₁]
        rw [div_le_div_iff₀ hDpos (by positivity)]
        have : 2 * B_U ≤ α_m * D := by
          have := mul_le_mul_of_nonneg_left hDge (le_of_lt hαm)
          rwa [mul_div_cancel₀ _ (ne_of_gt hαm)] at this
        linarith
      calc
        α₁ * U₁.eval (t : ℝ) ≤ (α_m / (2 * B_U)) * B_U :=
          mul_le_mul hαle hUle (hU₁_nn t) (by positivity)
        _ = α_m / 2 := by field_simp [show (B_U : ℝ) ≠ 0 by linarith]
    calc
      α₁ * W₁.eval (t : ℝ) = (α₁ * U₁.eval (t : ℝ)) * W_m.eval (t : ℝ) := by
        simp [W₁]; ring
      _ ≤ (α_m / 2) * W_m.eval (t : ℝ) :=
        mul_le_mul_of_nonneg_right hαU (hWnn t)
  · intro j hj1 hj2 t
    let jf : Fin g.k := ⟨j, hj2⟩
    have hjf : jf ∈ newSteps := Finset.mem_filter.mpr ⟨Finset.mem_univ jf, hj1⟩
    have hW₁_eq : W₁ = Rest jf * F jf := by
      dsimp only [W₁, U₁, V_lock, Rest]
      rw [← Finset.mul_prod_erase newSteps F hjf]
      ring
    have hDge : 2 * M jf * B jf ≤ D := by
      have h1 : 2 * M jf * B jf ≤ ∑ i ∈ newSteps, (2 * M i * B i) :=
        Finset.single_le_sum hterm_nn hjf
      dsimp [D]
      linarith
    have hMj_pos : 0 < M jf := hMpos jf hjf
    have hBj_pos : 0 < B jf := lt_of_lt_of_le (by norm_num) (hB1 jf)
    have hαle : α₁ ≤ 1 / (2 * M jf * B jf) := by
      dsimp [α₁]
      exact one_div_le_one_div_of_le (by positivity) hDge
    have hRest_le : (Rest jf).eval (t : ℝ) ≤ B jf := (le_abs_self _).trans (hB_le jf t)
    have hαRest : α₁ * (Rest jf).eval (t : ℝ) ≤ 1 / (2 * M jf) := by
      calc
        α₁ * (Rest jf).eval (t : ℝ)
          ≤ (1 / (2 * M jf * B jf)) * B jf :=
            mul_le_mul hαle hRest_le (hRest_nn jf hjf t) (by positivity)
        _ = 1 / (2 * M jf) := by field_simp [ne_of_gt hMj_pos, ne_of_gt hBj_pos]
    have hstep1 :
        α₁ * W₁.eval (t : ℝ) ≤ (1 / (2 * M jf)) * (F jf).eval (t : ℝ) := by
      rw [hW₁_eq, Polynomial.eval_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hαRest (hF_nn jf hjf t)
    have hstep2 :
        |(E jf).eval (t : ℝ)| + (1 / (2 * M jf)) * (F jf).eval (t : ℝ) ≤ M jf := by
      simpa [F, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow] using
        quad_lock_ineq (q := (E jf).eval (t : ℝ)) hMj_pos
    have hcomb : |(E jf).eval (t : ℝ)| + α₁ * W₁.eval (t : ℝ) ≤ M jf := by linarith
    simpa [E, M, jf, Polynomial.eval_sub] using hcomb

-- Module C: Double tent bump, Weierstrass approximation, and 3-step overshoot

private noncomputable def tent (a w t : ℝ) : ℝ := max 0 (1 - |t - a| / w)

private lemma tent_continuous (a w : ℝ) : Continuous (tent a w) := by
  unfold tent
  fun_prop

private lemma tent_nonneg (a w t : ℝ) : 0 ≤ tent a w t := le_max_left _ _

private lemma tent_le_one (a : ℝ) {w : ℝ} (hw : 0 < w) (t : ℝ) : tent a w t ≤ 1 := by
  unfold tent
  refine max_le (by norm_num) ?_
  have : 0 ≤ |t - a| / w := div_nonneg (abs_nonneg _) (le_of_lt hw)
  linarith

private lemma tent_self (a w : ℝ) : tent a w a = 1 := by
  unfold tent
  simp

private lemma tent_eq_zero_of_abs_ge {a w t : ℝ} (hw : 0 < w) (h : w ≤ |t - a|) :
    tent a w t = 0 := by
  unfold tent
  apply max_eq_left
  have : 1 ≤ |t - a| / w := (one_le_div hw).mpr h
  linarith

private noncomputable def twoTent (c w η t : ℝ) : ℝ :=
  η * tent c w t - (9 / 10 : ℝ) * η * tent (c + 2 * w) w t

private lemma twoTent_continuous (c w η : ℝ) : Continuous (twoTent c w η) := by
  unfold twoTent
  exact (continuous_const.mul (tent_continuous c w)).sub
    (continuous_const.mul (tent_continuous (c + 2 * w) w))

private lemma twoTent_self (c : ℝ) {w : ℝ} (hw : 0 < w) (η : ℝ) :
    twoTent c w η c = η := by
  unfold twoTent
  have h1 : tent c w c = 1 := tent_self c w
  have h2 : tent (c + 2 * w) w c = 0 := by
    apply tent_eq_zero_of_abs_ge hw
    have : c - (c + 2 * w) = -(2 * w) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
    linarith
  rw [h1, h2]
  ring

private lemma twoTent_second (c : ℝ) {w : ℝ} (hw : 0 < w) (η : ℝ) :
    twoTent c w η (c + 2 * w) = -(9 / 10 : ℝ) * η := by
  unfold twoTent
  have h1 : tent c w (c + 2 * w) = 0 := by
    apply tent_eq_zero_of_abs_ge hw
    have : c + 2 * w - c = 2 * w := by ring
    rw [this, abs_of_pos (by linarith)]
    linarith
  have h2 : tent (c + 2 * w) w (c + 2 * w) = 1 := tent_self (c + 2 * w) w
  rw [h1, h2]
  ring

private lemma twoTent_abs_le (c : ℝ) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) (t : ℝ) :
    |twoTent c w η t| ≤ η := by
  unfold twoTent
  by_cases h : t ≤ c + w
  · have h2 : tent (c + 2 * w) w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    rw [h2, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hη) (tent_nonneg _ _ _))]
    have hle := tent_le_one c hw t
    nlinarith
  · have h1 : tent c w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [h1, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (tent_nonneg _ _ _))]
    have hle := tent_le_one (c + 2 * w) hw t
    nlinarith

private lemma twoTent_eq_zero_outside {c w η t : ℝ} (hw : 0 < w)
    (ht : t ≤ c - w ∨ c + 3 * w ≤ t) : twoTent c w η t = 0 := by
  unfold twoTent
  rcases ht with hL | hR
  · have h1 : tent c w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have h2 : tent (c + 2 * w) w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    rw [h1, h2]; ring
  · have h1 : tent c w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : tent (c + 2 * w) w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [h1, h2]; ring

private lemma twoTent_near_top {c w η t : ℝ} (hw : 0 < w) (hη : 0 < η)
    (ht : (995 / 1000 : ℝ) * η ≤ |twoTent c w η t|) :
    c - w ≤ t ∧ t ≤ c + w ∧ (995 / 1000 : ℝ) * η ≤ twoTent c w η t := by
  by_cases hgt : c + w ≤ t
  · exfalso
    have h1 : tent c w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_of_nonneg (by linarith)]
      linarith
    have habs : |twoTent c w η t| ≤ (9 / 10 : ℝ) * η := by
      unfold twoTent
      rw [h1, mul_zero, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) (tent_nonneg _ _ _))]
      have hle := tent_le_one (c + 2 * w) hw t
      nlinarith
    linarith
  · have hlt : t < c + w := lt_of_not_ge hgt
    have h2 : tent (c + 2 * w) w t = 0 := by
      apply tent_eq_zero_of_abs_ge hw
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hval : twoTent c w η t = η * tent c w t := by unfold twoTent; rw [h2]; ring
    have hnn : 0 ≤ twoTent c w η t := by
      rw [hval]
      exact mul_nonneg (le_of_lt hη) (tent_nonneg _ _ _)
    rw [abs_of_nonneg hnn] at ht
    have hleft : c - w ≤ t := by
      by_contra hlt2
      have h0 : twoTent c w η t = 0 := twoTent_eq_zero_outside hw (Or.inl (by linarith))
      linarith
    exact ⟨hleft, le_of_lt hlt, ht⟩

private lemma exists_good_perturbation {k₀ : ℕ} (x₀ : Fin (k₀ + 1) → I)
    {W : ℝ[X]} (hWne : W ≠ 0) (hWnn : ∀ t : I, 0 ≤ W.eval (t : ℝ))
    {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ (c' r η w : ℝ) (R : ℝ[X]),
      0 < r ∧ 0 < η ∧ 0 < w ∧
      (omegaPoly x₀).eval c' ≠ 0 ∧
      c' ∈ I ∧ (c' + 2 * w) ∈ I ∧ (c' + r) ∈ I ∧
      3 * w ≤ r / 2 ∧
      (∀ t : I, |(omegaPoly x₀).eval (t : ℝ) / (omegaPoly x₀).eval c'| ≤ (10 / 9 : ℝ)) ∧
      (1 / 2 : ℝ) ≤ (omegaPoly x₀).eval (c' + r) / (omegaPoly x₀).eval c' ∧
      (∀ t : ℝ, c' - w ≤ t → t ≤ c' + 3 * w →
        (98 / 100 : ℝ) ≤ (omegaPoly x₀).eval t / (omegaPoly x₀).eval c' ∧
        (omegaPoly x₀).eval t / (omegaPoly x₀).eval c' ≤ (102 / 100 : ℝ)) ∧
      (10 : ℝ) + 3 * η ≤ (1 / 10 : ℝ) * (η * r / w) ∧
      (∀ t : I, |(W * R).eval (t : ℝ)| ≤ (α / 2) * W.eval (t : ℝ)) ∧
      (∀ t : I, |(W * R).eval (t : ℝ)| ≤ (1 / 2 : ℝ) ^ m) ∧
      (∀ t : I, |(W * R).eval (t : ℝ) - twoTent c' w η (t : ℝ)| ≤ η / 1000) := by
  let ω := omegaPoly x₀
  have hωne : ω ≠ 0 := omegaPoly_ne_zero x₀
  obtain ⟨cstar, hcstar⟩ := poly_exists_max_abs_I ω
  let Mω : ℝ := |ω.eval (cstar : ℝ)|
  have hMωpos : 0 < Mω := by
    obtain ⟨t0, ht0Ioo, ht0ne⟩ := poly_exists_eval_ne_zero_Ioo hωne (a := -1) (b := 1) (by norm_num)
    exact lt_of_lt_of_le (abs_pos.mpr ht0ne) (hcstar ⟨t0, le_of_lt ht0Ioo.1, le_of_lt ht0Ioo.2⟩)
  have hωcont : ContinuousAt (fun t : ℝ => |ω.eval t|) (cstar : ℝ) :=
    (ω.continuous.abs).continuousAt
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hωcont (Mω / 10) (by positivity)
  let a : ℝ := max (-1 : ℝ) ((cstar : ℝ) - δ₁)
  let b : ℝ := min (1 : ℝ) ((cstar : ℝ) + δ₁)
  have hab : a < b := by
    have hc1 : -1 ≤ (cstar : ℝ) := cstar.2.1
    have hc2 : (cstar : ℝ) ≤ 1 := cstar.2.2
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨c', hc'Ioo, hWc'ne⟩ := poly_exists_eval_ne_zero_Ioo hWne hab
  have hc'lt1 : c' < 1 := lt_of_lt_of_le hc'Ioo.2 (min_le_left _ _)
  have hc'gt : -1 < c' := lt_of_le_of_lt (le_max_left _ _) hc'Ioo.1
  have hc'I : c' ∈ I := ⟨le_of_lt hc'gt, le_of_lt hc'lt1⟩
  have hWc'pos : 0 < W.eval c' := lt_of_le_of_ne (hWnn ⟨c', hc'I⟩) (Ne.symm hWc'ne)
  have hc'dist : dist c' (cstar : ℝ) < δ₁ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h1 : (cstar : ℝ) - δ₁ < c' := lt_of_le_of_lt (le_max_right _ _) hc'Ioo.1
    have h2 : c' < (cstar : ℝ) + δ₁ := lt_of_lt_of_le hc'Ioo.2 (min_le_right _ _)
    constructor <;> linarith
  have hωc'_ge : (9 / 10 : ℝ) * Mω ≤ |ω.eval c'| := by
    have hdist := hδ₁ hc'dist
    rw [Real.dist_eq] at hdist
    have := abs_sub_lt_iff.mp hdist
    dsimp [Mω] at *
    linarith
  have hωc'_ne : ω.eval c' ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hωc'_ge
    linarith
  let L : ℝ → ℝ := fun t => ω.eval t / ω.eval c'
  have hL_le : ∀ t : I, |L (t : ℝ)| ≤ 10 / 9 := by
    intro t
    dsimp [L]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hωc'_ne)]
    have htM : |ω.eval (t : ℝ)| ≤ Mω := hcstar t
    linarith
  have hLcont : ContinuousAt L c' :=
    (ω.continuous.div_const (ω.eval c')).continuousAt
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousAt_iff.mp hLcont (1 / 50) (by norm_num)
  have hLc' : L c' = 1 := div_self hωc'_ne
  let r : ℝ := min ((1 - c') / 2) (δ₂ / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  have ht0I : c' + r ∈ I := by
    have hr1 : r ≤ (1 - c') / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hLt0 : (1 / 2 : ℝ) ≤ L (c' + r) := by
    have hd : dist (c' + r) c' < δ₂ := by
      rw [Real.dist_eq]
      have : c' + r - c' = r := by ring
      rw [this, abs_of_pos hrpos]
      have hr2 : r ≤ δ₂ / 2 := min_le_right _ _
      linarith
    have h1 := hδ₂ hd
    rw [hLc', Real.dist_eq, abs_sub_lt_iff] at h1
    linarith
  obtain ⟨M_W, hMW1, hMW⟩ := poly_exists_upper_bound_I W
  have hMWpos : 0 < M_W := lt_of_lt_of_le (by norm_num) hMW1
  let B : ℝ := min (α / 2) ((1 / 2 : ℝ) ^ m / M_W)
  have hBpos : 0 < B := lt_min (by positivity) (by positivity)
  let η : ℝ := B * W.eval c' / 4
  have hηpos : 0 < η := by positivity
  obtain ⟨δ₃, hδ₃pos, hδ₃⟩ :=
    Metric.continuousAt_iff.mp (W.continuous.continuousAt (x := c')) (W.eval c' / 2) (by positivity)
  let w : ℝ :=
    min (min ((1 + c') / 4) ((1 - c') / 4))
      (min (min (r / 6) (min (δ₂ / 4) (δ₃ / 4))) (η * r / (10 * (10 + 3 * η))))
  have hwpos : 0 < w := by
    refine lt_min (lt_min (by linarith) (by linarith)) ?_
    refine lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) ?_
    positivity
  have hw_c1 : w ≤ (1 + c') / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hw_c2 : w ≤ (1 - c') / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hw_r : w ≤ r / 6 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw_δ2 : w ≤ δ₂ / 4 :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hw_δ3 : w ≤ δ₃ / 4 :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hw_big : w ≤ η * r / (10 * (10 + 3 * η)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hc'2wI : c' + 2 * w ∈ I := ⟨by linarith, by linarith⟩
  have h3w_r : 3 * w ≤ r / 2 := by linarith
  have hL_win : ∀ t : ℝ, c' - w ≤ t → t ≤ c' + 3 * w →
      (98 / 100 : ℝ) ≤ L t ∧ L t ≤ (102 / 100 : ℝ) := by
    intro t ht1 ht2
    have hd : dist t c' < δ₂ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have h1 := hδ₂ hd
    rw [hLc', Real.dist_eq, abs_sub_lt_iff] at h1
    constructor <;> linarith
  have hW_win : ∀ t : ℝ, c' - w ≤ t → t ≤ c' + 3 * w → W.eval c' / 2 ≤ W.eval t := by
    intro t ht1 ht2
    have hd : dist t c' < δ₃ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have h1 := hδ₃ hd
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    linarith
  have hslope : (10 : ℝ) + 3 * η ≤ (1 / 10 : ℝ) * (η * r / w) := by
    have hdenom : 0 < 10 * (10 + 3 * η) := by positivity
    have h1 : w * (10 * (10 + 3 * η)) ≤ η * r := (le_div_iff₀ hdenom).mp hw_big
    have h2 : 10 * (10 + 3 * η) ≤ η * r / w := (le_div_iff₀ hwpos).mpr (by linarith)
    linarith
  let Wfloor : ℝ → ℝ := fun t => max (W.eval t) (W.eval c' / 2)
  have hWfloor_pos : ∀ t : ℝ, 0 < Wfloor t := fun t =>
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let h : ℝ → ℝ := fun t => twoTent c' w η t / Wfloor t
  have hcont : Continuous h :=
    (twoTent_continuous c' w η).div
      (W.continuous.max continuous_const)
      (fun t => ne_of_gt (hWfloor_pos t))
  have hWh_eq : ∀ t : ℝ, W.eval t * h t = twoTent c' w η t := by
    intro t
    by_cases hwin : c' - w ≤ t ∧ t ≤ c' + 3 * w
    · have hWf : Wfloor t = W.eval t := max_eq_left (hW_win t hwin.1 hwin.2)
      have hWtne : W.eval t ≠ 0 := by linarith [hW_win t hwin.1 hwin.2]
      dsimp [h]
      rw [hWf, mul_div_cancel₀ _ hWtne]
    · have hout : t ≤ c' - w ∨ c' + 3 * w ≤ t := by
        rcases not_and_or.mp hwin with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hg0 : twoTent c' w η t = 0 := twoTent_eq_zero_outside hwpos hout
      simp [h, hg0]
  have hh_le : ∀ t : ℝ, |h t| ≤ B / 2 := by
    intro t
    dsimp [h]
    rw [abs_div, abs_of_pos (hWfloor_pos t)]
    have h1 : |twoTent c' w η t| ≤ η := twoTent_abs_le c' hwpos hηpos t
    have h2 : W.eval c' / 2 ≤ Wfloor t := le_max_right _ _
    calc
      |twoTent c' w η t| / Wfloor t ≤ η / (W.eval c' / 2) :=
        div_le_div₀ (le_of_lt hηpos) h1 (by positivity) h2
      _ = B / 2 := by dsimp [η]; field_simp [ne_of_gt hWc'pos]; ring
  let εR : ℝ := min (B / 2) (η / (1000 * M_W))
  have hεRpos : 0 < εR := lt_min (by positivity) (by positivity)
  obtain ⟨R, hR⟩ :=
    exists_polynomial_near_of_continuousOn (-1) 1 h hcont.continuousOn εR hεRpos
  refine ⟨c', r, η, w, R, hrpos, hηpos, hwpos, hωc'_ne, hc'I, hc'2wI, ht0I, h3w_r,
    hL_le, hLt0, hL_win, hslope, ?_, ?_, ?_⟩
  · intro t
    have hRdiff : |R.eval (t : ℝ) - h (t : ℝ)| ≤ B / 2 :=
      (le_of_lt (hR (t : ℝ) t.2)).trans (min_le_left _ _)
    have hRle : |R.eval (t : ℝ)| ≤ B := by
      have htri : |R.eval (t : ℝ)| ≤ |R.eval (t : ℝ) - h (t : ℝ)| + |h (t : ℝ)| := by
        have := abs_add_le (R.eval (t : ℝ) - h (t : ℝ)) (h (t : ℝ))
        simpa [sub_add_cancel] using this
      linarith [hh_le (t : ℝ)]
    have hBα : B ≤ α / 2 := min_le_left _ _
    rw [Polynomial.eval_mul, abs_mul, abs_of_nonneg (hWnn t)]
    have hRα : |R.eval (t : ℝ)| ≤ α / 2 := le_trans hRle hBα
    calc
      W.eval (t : ℝ) * |R.eval (t : ℝ)| ≤ W.eval (t : ℝ) * (α / 2) :=
        mul_le_mul_of_nonneg_left hRα (hWnn t)
      _ = (α / 2) * W.eval (t : ℝ) := mul_comm _ _
  · intro t
    have hRdiff : |R.eval (t : ℝ) - h (t : ℝ)| ≤ B / 2 :=
      (le_of_lt (hR (t : ℝ) t.2)).trans (min_le_left _ _)
    have hRle : |R.eval (t : ℝ)| ≤ B := by
      have htri : |R.eval (t : ℝ)| ≤ |R.eval (t : ℝ) - h (t : ℝ)| + |h (t : ℝ)| := by
        have := abs_add_le (R.eval (t : ℝ) - h (t : ℝ)) (h (t : ℝ))
        simpa [sub_add_cancel] using this
      linarith [hh_le (t : ℝ)]
    have hBm : B ≤ (1 / 2 : ℝ) ^ m / M_W := min_le_right _ _
    have hWle : W.eval (t : ℝ) ≤ M_W := (le_abs_self _).trans (hMW t)
    rw [Polynomial.eval_mul, abs_mul, abs_of_nonneg (hWnn t)]
    calc
      W.eval (t : ℝ) * |R.eval (t : ℝ)|
        ≤ M_W * ((1 / 2 : ℝ) ^ m / M_W) :=
          mul_le_mul hWle (le_trans hRle hBm) (abs_nonneg _) (le_of_lt hMWpos)
      _ = (1 / 2 : ℝ) ^ m := mul_div_cancel₀ _ (ne_of_gt hMWpos)
  · intro t
    have hRdiff : |R.eval (t : ℝ) - h (t : ℝ)| ≤ η / (1000 * M_W) :=
      (le_of_lt (hR (t : ℝ) t.2)).trans (min_le_right _ _)
    have hWle : W.eval (t : ℝ) ≤ M_W := (le_abs_self _).trans (hMW t)
    have hrew : (W * R).eval (t : ℝ) - twoTent c' w η (t : ℝ) =
        W.eval (t : ℝ) * (R.eval (t : ℝ) - h (t : ℝ)) := by
      rw [Polynomial.eval_mul, ← hWh_eq (t : ℝ)]
      ring
    rw [hrew, abs_mul, abs_of_nonneg (hWnn t)]
    calc
      W.eval (t : ℝ) * |R.eval (t : ℝ) - h (t : ℝ)|
        ≤ M_W * (η / (1000 * M_W)) :=
          mul_le_mul hWle hRdiff (abs_nonneg _) (le_of_lt hMWpos)
      _ = η / 1000 := by field_simp [ne_of_gt hMWpos]

private lemma three_step_overshoot {k₀ : ℕ} {x₀ : Fin (k₀ + 1) → I} {p₀ : Fin (k₀ + 1) → ℝ[X]}
    {P₀ Q : ℝ[X]} {c' r η w : ℝ}
    (hp₀_last : p₀ (Fin.last k₀) = P₀)
    (hr : 0 < r) (hη : 0 < η) (hw : 0 < w)
    (hωc'_ne : (omegaPoly x₀).eval c' ≠ 0)
    (hc'I : c' ∈ I) (hc'2wI : c' + 2 * w ∈ I) (ht0I : c' + r ∈ I)
    (h3w_r : 3 * w ≤ r / 2)
    (hL_le : ∀ t : I, |(omegaPoly x₀).eval (t : ℝ) / (omegaPoly x₀).eval c'| ≤ (10 / 9 : ℝ))
    (hLt0 : (1 / 2 : ℝ) ≤ (omegaPoly x₀).eval (c' + r) / (omegaPoly x₀).eval c')
    (hL_win : ∀ t : ℝ, c' - w ≤ t → t ≤ c' + 3 * w →
      (98 / 100 : ℝ) ≤ (omegaPoly x₀).eval t / (omegaPoly x₀).eval c' ∧
      (omegaPoly x₀).eval t / (omegaPoly x₀).eval c' ≤ (102 / 100 : ℝ))
    (hslope : (10 : ℝ) + 3 * η ≤ (1 / 10 : ℝ) * (η * r / w))
    (hQapprox : ∀ t : I, |Q.eval (t : ℝ) - twoTent c' w η (t : ℝ)| ≤ η / 1000)
    (g : GreedyRun (P₀ + Q) k₀ x₀ p₀)
    (hgend : g.p (Fin.last g.k) = P₀ + Q) :
    ∃ (hk3 : k₀ + 3 ≤ g.k),
      (10 : ℝ) ≤ |(P₀ + Q).eval (g.x ⟨k₀ + 3, by omega⟩ : ℝ) -
        (g.p ⟨k₀ + 2, by omega⟩).eval (g.x ⟨k₀ + 3, by omega⟩ : ℝ)| := by
  let P₁ := P₀ + Q
  let ω := omegaPoly x₀
  let L : ℝ → ℝ := fun t => ω.eval t / ω.eval c'
  have hgk : k₀ ≤ g.k := g.hk
  have hQ_bound : ∀ t : I, |Q.eval (t : ℝ)| ≤ (1001 / 1000 : ℝ) * η := by
    intro t
    have h1 := hQapprox t
    have h2 := twoTent_abs_le c' hw hη (t : ℝ)
    have htri : |Q.eval (t : ℝ)| ≤ |Q.eval (t : ℝ) - twoTent c' w η (t : ℝ)| + |twoTent c' w η (t : ℝ)| := by
      have := abs_add_le (Q.eval (t : ℝ) - twoTent c' w η (t : ℝ)) (twoTent c' w η (t : ℝ))
      simpa [sub_add_cancel] using this
    linarith
  have hpk0 : g.p ⟨k₀, by omega⟩ = P₀ := by
    simpa [hp₀_last] using g.p_ext (Fin.last k₀)
  have hQc'_ge : (999 / 1000 : ℝ) * η ≤ |Q.eval c'| := by
    have h1 := hQapprox ⟨c', hc'I⟩
    have h2 := twoTent_self c' hw η
    rw [h2] at h1
    have h3 := (abs_sub_le_iff.mp h1).2
    have : (999 / 1000 : ℝ) * η ≤ Q.eval c' := by linarith
    exact le_trans this (le_abs_self _)
  have hk1 : k₀ < g.k := by
    by_contra hle
    have heq : g.k = k₀ := by omega
    have hPeq : P₀ + Q = P₀ := by
      have hlast : (⟨k₀, by omega⟩ : Fin (g.k + 1)) = Fin.last g.k :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [← hgend, ← hlast, hpk0]
    have hQ0 : Q = 0 := by
      have := congrArg (fun p => p - P₀) hPeq
      simpa using this
    rw [hQ0, Polynomial.eval_zero, abs_zero] at hQc'_ge
    linarith
  let c₁ : I := g.x ⟨k₀ + 1, by omega⟩
  have hQc1_ge : (999 / 1000 : ℝ) * η ≤ |Q.eval (c₁ : ℝ)| := by
    have hgr := g.greedy k₀ le_rfl hk1 ⟨c', hc'I⟩
    rw [hpk0] at hgr
    simp only [Polynomial.eval_add, add_sub_cancel_left] at hgr
    exact le_trans hQc'_ge hgr
  have hQc1_le : |Q.eval (c₁ : ℝ)| ≤ (1001 / 1000 : ℝ) * η := hQ_bound c₁
  have htwo_c1 : (995 / 1000 : ℝ) * η ≤ |twoTent c' w η (c₁ : ℝ)| := by
    have h1 := hQapprox c₁
    have htri : |Q.eval (c₁ : ℝ)| - |twoTent c' w η (c₁ : ℝ)| ≤
        |Q.eval (c₁ : ℝ) - twoTent c' w η (c₁ : ℝ)| := abs_sub_abs_le_abs_sub _ _
    linarith
  obtain ⟨hc1_L, hc1_R, htwo_c1_pos⟩ := twoTent_near_top hw hη htwo_c1
  have hQc1_pos : (994 / 1000 : ℝ) * η ≤ Q.eval (c₁ : ℝ) := by
    have h1 := (abs_sub_le_iff.mp (hQapprox c₁)).2
    linarith
  have hQc1_ub : Q.eval (c₁ : ℝ) ≤ (1001 / 1000 : ℝ) * η :=
    le_trans (le_abs_self _) hQc1_le
  have hLc1 : (98 / 100 : ℝ) ≤ L (c₁ : ℝ) ∧ L (c₁ : ℝ) ≤ (102 / 100 : ℝ) :=
    hL_win (c₁ : ℝ) hc1_L (by linarith)
  have hLc1_pos : 0 < L (c₁ : ℝ) := by linarith [hLc1.1]
  have hωc1_ne : ω.eval (c₁ : ℝ) ≠ 0 := by
    intro h0
    have : L (c₁ : ℝ) = 0 := by simp [L, h0]
    linarith
  let A₁ : ℝ := Q.eval (c₁ : ℝ) / L (c₁ : ℝ)
  have hA1_lb : (95 / 100 : ℝ) * η ≤ A₁ := by
    dsimp [A₁]
    rw [le_div_iff₀ hLc1_pos]
    nlinarith [hLc1.2]
  have hA1_ub : A₁ ≤ (105 / 100 : ℝ) * η := by
    dsimp [A₁]
    rw [div_le_iff₀ hLc1_pos]
    nlinarith [hLc1.1]
  have hω0_eq : (∏ i : Fin (k₀ + 1), (X - C (g.x ⟨i.1, by omega⟩ : ℝ))) = ω := by
    unfold ω omegaPoly
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [g.x_ext i]
  have hE1_eval : ∀ t : ℝ,
      (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval t = Q.eval t - A₁ * L t := by
    intro t
    have hnew := g.newton k₀ le_rfl hk1
    dsimp only at hnew
    rw [hpk0, hω0_eq] at hnew
    have hE0eq : P₀ + Q - P₀ = Q := by ring
    rw [hE0eq] at hnew
    have hcoef : Q.eval (c₁ : ℝ) / ω.eval (c₁ : ℝ) * ω.eval t = A₁ * L t := by
      dsimp [A₁, L]
      rw [div_div_eq_mul_div, div_mul_div_comm]
      have h1 : Q.eval (c₁ : ℝ) * ω.eval c' * ω.eval t =
          (Q.eval (c₁ : ℝ) * ω.eval t) * ω.eval c' := by ring
      rw [h1, mul_div_mul_right _ _ hωc'_ne, div_mul_eq_mul_div]
    dsimp [P₁]
    rw [hnew, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hcoef]
    ring
  have hE1_t2 : (183 / 100 : ℝ) * η ≤ |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c' + 2 * w)| := by
    rw [hE1_eval]
    have hQ2 : Q.eval (c' + 2 * w) ≤ -(899 / 1000 : ℝ) * η := by
      have h1 := (abs_sub_le_iff.mp (hQapprox ⟨c' + 2 * w, hc'2wI⟩)).1
      have h2 := twoTent_second c' hw η
      linarith
    have hL2 : (98 / 100 : ℝ) ≤ L (c' + 2 * w) :=
      (hL_win (c' + 2 * w) (by linarith) (by linarith)).1
    have hAL2 : (931 / 1000 : ℝ) * η ≤ A₁ * L (c' + 2 * w) := by
      nlinarith
    have hneg : Q.eval (c' + 2 * w) - A₁ * L (c' + 2 * w) ≤ -(183 / 100 : ℝ) * η := by linarith
    have habs : (183 / 100 : ℝ) * η ≤ -(Q.eval (c' + 2 * w) - A₁ * L (c' + 2 * w)) := by linarith
    exact le_trans habs (neg_le_abs _)
  have hk2 : k₀ + 1 < g.k := by
    by_contra hle
    have heq : g.k = k₀ + 1 := by omega
    have hlast : (⟨k₀ + 1, by omega⟩ : Fin (g.k + 1)) = Fin.last g.k :=
      Fin.ext (by simp [Fin.last]; omega)
    have hzero : P₁ - g.p ⟨k₀ + 1, by omega⟩ = 0 := by
      rw [hlast, hgend]
      exact sub_self _
    rw [hzero, Polynomial.eval_zero, abs_zero] at hE1_t2
    linarith
  let c₂ : I := g.x ⟨k₀ + 2, by omega⟩
  have hE1_c2_ge : (183 / 100 : ℝ) * η ≤ |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ)| := by
    have hgr := g.greedy (k₀ + 1) (by omega) hk2 ⟨c' + 2 * w, hc'2wI⟩
    have hE1_t2' : (183 / 100 : ℝ) * η ≤
        |(P₀ + Q).eval (c' + 2 * w) - (g.p ⟨k₀ + 1, by omega⟩).eval (c' + 2 * w)| := by
      simpa [P₁, Polynomial.eval_sub] using hE1_t2
    have hcomb := le_trans hE1_t2' hgr
    simpa [P₁, c₂, Polynomial.eval_sub] using hcomb
  have hc2_win : c' - w ≤ (c₂ : ℝ) ∧ (c₂ : ℝ) ≤ c' + 3 * w := by
    by_contra hnot
    have hout : (c₂ : ℝ) ≤ c' - w ∨ c' + 3 * w ≤ (c₂ : ℝ) := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hg0 : twoTent c' w η (c₂ : ℝ) = 0 := twoTent_eq_zero_outside hw hout
    have hQ2 : |Q.eval (c₂ : ℝ)| ≤ η / 1000 := by
      simpa [hg0] using hQapprox c₂
    have hAL2 : |A₁ * L (c₂ : ℝ)| ≤ (105 / 100 : ℝ) * η * (10 / 9 : ℝ) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul hA1_ub (hL_le c₂) (abs_nonneg _) (by positivity)
    have htri : |Q.eval (c₂ : ℝ) - A₁ * L (c₂ : ℝ)| ≤ |Q.eval (c₂ : ℝ)| + |A₁ * L (c₂ : ℝ)| :=
      abs_sub _ _
    rw [hE1_eval] at hE1_c2_ge
    linarith
  have hLc2 : (98 / 100 : ℝ) ≤ L (c₂ : ℝ) ∧ L (c₂ : ℝ) ≤ (102 / 100 : ℝ) :=
    hL_win (c₂ : ℝ) hc2_win.1 hc2_win.2
  have hLc2_pos : 0 < L (c₂ : ℝ) := by linarith [hLc2.1]
  have hωc2_ne : ω.eval (c₂ : ℝ) ≠ 0 := by
    intro h0
    have : L (c₂ : ℝ) = 0 := by simp [L, h0]
    linarith
  have hc2_ne_c1 : (c₂ : ℝ) ≠ (c₁ : ℝ) := by
    intro heq
    have hfin := g.inj (Subtype.ext heq)
    have hval := congrArg Fin.val hfin
    dsimp at hval
    omega
  have hc21_pos : 0 < |(c₂ : ℝ) - (c₁ : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hc2_ne_c1)
  have hc21_le : |(c₂ : ℝ) - (c₁ : ℝ)| ≤ 4 * w := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hω1_eq :
      (∏ i : Fin (k₀ + 2), (X - C (g.x ⟨i.1, by omega⟩ : ℝ))) =
      ω * (X - C (c₁ : ℝ)) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
  have hE2_eval : ∀ t : ℝ,
      (P₁ - g.p ⟨k₀ + 2, by omega⟩).eval t =
        (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval t -
        (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) *
          ((L t / L (c₂ : ℝ)) * ((t - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ)))) := by
    intro t
    have hnew := g.newton (k₀ + 1) (by omega) hk2
    dsimp only at hnew
    rw [hω1_eq] at hnew
    have hsub_ne : (c₂ : ℝ) - (c₁ : ℝ) ≠ 0 := sub_ne_zero.mpr hc2_ne_c1
    have hLrat : L t / L (c₂ : ℝ) = ω.eval t / ω.eval (c₂ : ℝ) := by
      dsimp [L]
      exact div_div_div_cancel_right₀ hωc'_ne _ _
    have hcoef :
        (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) /
            (ω * (X - C (c₁ : ℝ))).eval (c₂ : ℝ) * (ω * (X - C (c₁ : ℝ))).eval t =
          (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) *
            ((L t / L (c₂ : ℝ)) * ((t - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ)))) := by
      rw [hLrat]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hωc2_ne, hsub_ne]
    have hE2_rew :
        (P₁ - g.p ⟨k₀ + 2, by omega⟩).eval t =
          (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval t -
            ((P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) /
              (ω * (X - C (c₁ : ℝ))).eval (c₂ : ℝ) * (ω * (X - C (c₁ : ℝ))).eval t) := by
      rw [Polynomial.eval_sub, hnew]
      simp only [P₁, c₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub]
      ring
    rw [hE2_rew, hcoef]
  have hE2_t0 : (10 : ℝ) ≤ |(P₁ - g.p ⟨k₀ + 2, by omega⟩).eval (c' + r)| := by
    rw [hE2_eval]
    have hE1_t0_le : |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c' + r)| ≤ 3 * η := by
      rw [hE1_eval]
      have hQ0 : |Q.eval (c' + r)| ≤ (1001 / 1000 : ℝ) * η := hQ_bound ⟨c' + r, ht0I⟩
      have hAL0 : |A₁ * L (c' + r)| ≤ (105 / 100 : ℝ) * η * (10 / 9 : ℝ) := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul hA1_ub (hL_le ⟨c' + r, ht0I⟩) (abs_nonneg _) (by positivity)
      have htri : |Q.eval (c' + r) - A₁ * L (c' + r)| ≤ |Q.eval (c' + r)| + |A₁ * L (c' + r)| :=
        abs_sub _ _
      linarith
    have hLt0_pos : 0 < L (c' + r) := by dsimp [L]; linarith
    have hLratio : (1 / 2 : ℝ) / (102 / 100 : ℝ) ≤ |L (c' + r) / L (c₂ : ℝ)| := by
      rw [abs_div, abs_of_pos hLt0_pos, abs_of_pos hLc2_pos]
      exact div_le_div₀ (le_of_lt hLt0_pos) hLt0 hLc2_pos hLc2.2
    have hdiff_ge : r / 2 ≤ (c' + r) - (c₁ : ℝ) := by linarith
    have hdiff_pos : 0 < (c' + r) - (c₁ : ℝ) := by linarith
    have htratio : (r / 2) / (4 * w) ≤ |((c' + r) - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ))| := by
      rw [abs_div, abs_of_pos hdiff_pos]
      exact div_le_div₀ (by positivity) hdiff_ge hc21_pos hc21_le
    have hmain_ge :
        (10 : ℝ) + 3 * η ≤
          |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) *
            ((L (c' + r) / L (c₂ : ℝ)) * (((c' + r) - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ))))| := by
      rw [abs_mul, abs_mul]
      have h1 : (183 / 100 : ℝ) * η * ((1 / 2 : ℝ) / (102 / 100 : ℝ)) ≤
          |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ)| * |L (c' + r) / L (c₂ : ℝ)| :=
        mul_le_mul hE1_c2_ge hLratio (by positivity) (abs_nonneg _)
      have h2 :
          ((183 / 100 : ℝ) * η * ((1 / 2 : ℝ) / (102 / 100 : ℝ))) * ((r / 2) / (4 * w)) ≤
          (|(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ)| * |L (c' + r) / L (c₂ : ℝ)|) *
            |((c' + r) - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ))| :=
        mul_le_mul h1 htratio (by positivity) (by positivity)
      have hconst : (1 / 10 : ℝ) * (η * r / w) ≤
          ((183 / 100 : ℝ) * η * ((1 / 2 : ℝ) / (102 / 100 : ℝ))) * ((r / 2) / (4 * w)) := by
        have hrew :
            ((183 / 100 : ℝ) * η * ((1 / 2 : ℝ) / (102 / 100 : ℝ))) * ((r / 2) / (4 * w)) =
            (183 / 1632 : ℝ) * (η * r / w) := by ring
        rw [hrew]
        have hpos : 0 < η * r / w := by positivity
        nlinarith
      rw [← mul_assoc]
      exact le_trans hslope (le_trans hconst h2)
    have hrev :
        |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) *
            ((L (c' + r) / L (c₂ : ℝ)) * (((c' + r) - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ))))| -
          |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c' + r)| ≤
        |(P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c' + r) -
          (P₁ - g.p ⟨k₀ + 1, by omega⟩).eval (c₂ : ℝ) *
            ((L (c' + r) / L (c₂ : ℝ)) * (((c' + r) - (c₁ : ℝ)) / ((c₂ : ℝ) - (c₁ : ℝ))))| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hk3 : k₀ + 3 ≤ g.k := by
    by_contra hlt
    have heq : g.k = k₀ + 2 := by omega
    have hlast : (⟨k₀ + 2, by omega⟩ : Fin (g.k + 1)) = Fin.last g.k :=
      Fin.ext (by simp [Fin.last]; omega)
    have hzero : P₁ - g.p ⟨k₀ + 2, by omega⟩ = 0 := by
      rw [hlast, hgend]
      exact sub_self _
    rw [hzero, Polynomial.eval_zero, abs_zero] at hE2_t0
    linarith
  refine ⟨hk3, ?_⟩
  have hgr := g.greedy (k₀ + 2) (by omega) (by omega) ⟨c' + r, ht0I⟩
  rw [Polynomial.eval_sub] at hE2_t0
  exact le_trans hE2_t0 hgr

-- Module D: Inductive stages, Banach limit in C(I, ℝ), and disproof

private structure Stage where
  P : ℝ[X]
  k : ℕ
  x : Fin (k + 1) → I
  p : Fin (k + 1) → ℝ[X]
  W : ℝ[X]
  α : ℝ
  hk1 : 1 ≤ k
  inj : Function.Injective x
  deg : ∀ j : Fin (k + 1), (p j).natDegree ≤ j.1
  interp : ∀ j : Fin (k + 1), ∀ i : Fin (k + 1), i.1 ≤ j.1 →
    (p j).eval (x i : ℝ) = P.eval (x i : ℝ)
  exact_last : p (Fin.last k) = P
  W_ne : W ≠ 0
  W_nn : ∀ t : I, 0 ≤ W.eval (t : ℝ)
  W_zero : ∀ i : Fin (k + 1), W.eval (x i : ℝ) = 0
  α_pos : 0 < α
  lock : ∀ (j : ℕ) (hj : j < k) (t : I),
    |P.eval (t : ℝ) - (p ⟨j, by omega⟩).eval (t : ℝ)| + α * W.eval (t : ℝ) ≤
      |P.eval (x ⟨j + 1, by omega⟩ : ℝ) - (p ⟨j, by omega⟩).eval (x ⟨j + 1, by omega⟩ : ℝ)|

private structure StageStep (m : ℕ) (s₀ s₁ : Stage) : Prop where
  hk : s₀.k + 3 ≤ s₁.k
  x_ext : ∀ j : Fin (s₀.k + 1), s₁.x ⟨j.1, by omega⟩ = s₀.x j
  p_ext : ∀ j : Fin (s₀.k + 1), s₁.p ⟨j.1, by omega⟩ = s₀.p j
  P_close_geom : ∀ t : I, |s₁.P.eval (t : ℝ) - s₀.P.eval (t : ℝ)| ≤ (1 / 2 : ℝ) ^ m
  P_close_weight : ∀ t : I, |s₁.P.eval (t : ℝ) - s₀.P.eval (t : ℝ)| ≤ (s₀.α / 2) * s₀.W.eval (t : ℝ)
  W_shrink : ∀ t : I, s₁.α * s₁.W.eval (t : ℝ) ≤ (s₀.α / 2) * s₀.W.eval (t : ℝ)
  overshoot : (10 : ℝ) ≤
    |s₁.P.eval (s₁.x ⟨s₀.k + 3, by omega⟩ : ℝ) -
      (s₁.p ⟨s₀.k + 2, by omega⟩).eval (s₁.x ⟨s₀.k + 3, by omega⟩ : ℝ)|

private noncomputable def stage0 : Stage where
  P := X
  k := 1
  x := fun j => if j.1 = 0 then ⟨1, by norm_num, by norm_num⟩ else ⟨-1, by norm_num, by norm_num⟩
  p := fun j => if j.1 = 0 then C 1 else X
  W := (X - C 1) ^ 2 * (X + C 1) ^ 2
  α := 1 / 16
  hk1 := le_rfl
  inj := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; have hv := congrArg Subtype.val hab; norm_num at hv
    · exfalso; simp at hab; have hv := congrArg Subtype.val hab; norm_num at hv
    · rfl
  deg := by
    intro j
    fin_cases j
    · simp
    · simp
  interp := by
    intro j i hij
    fin_cases j <;> fin_cases i
    · simp
    · exfalso; simp at hij
    · simp
    · simp
  exact_last := by simp [Fin.last]
  W_ne := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  W_nn := by
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  W_zero := by
    intro i
    fin_cases i <;> simp
  α_pos := by norm_num
  lock := by
    intro j hj t
    have hj0 : j = 0 := by omega
    subst hj0
    have ht1 : -1 ≤ (t : ℝ) := t.2.1
    have ht2 : (t : ℝ) ≤ 1 := t.2.2
    simp only [Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, ite_true,
      show (1 : ℕ) ≠ 0 by omega, ite_false]
    have habs1 : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have habs2 : |(-1 : ℝ) - 1| = 2 := by norm_num
    rw [habs1, habs2]
    have hprod : ((t : ℝ) - 1) ^ 2 * ((t : ℝ) + 1) ^ 2 ≤ 16 * (1 + (t : ℝ)) := by
      have ha : 0 ≤ 1 - (t : ℝ) := by linarith
      have hb : 0 ≤ 1 + (t : ℝ) := by linarith
      have ha2 : (1 - (t : ℝ)) ^ 2 ≤ 4 := by nlinarith
      have hc : (1 - (t : ℝ)) ^ 2 * (1 + (t : ℝ)) ≤ 8 := by nlinarith
      nlinarith
    linarith

private lemma stage0_lock0 (t : I) :
    |stage0.P.eval (t : ℝ)| + stage0.α * stage0.W.eval (t : ℝ) ≤
      |stage0.P.eval (stage0.x ⟨0, by omega⟩ : ℝ)| := by
  have ht1 : -1 ≤ (t : ℝ) := t.2.1
  have ht2 : (t : ℝ) ≤ 1 := t.2.2
  simp only [stage0, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, ite_true, abs_one]
  by_cases hnonneg : 0 ≤ (t : ℝ)
  · rw [abs_of_nonneg hnonneg]
    have h1 : (1 - (t : ℝ)) * (1 + (t : ℝ)) ^ 2 ≤ 4 := by nlinarith
    have h2 : ((t : ℝ) - 1) ^ 2 * ((t : ℝ) + 1) ^ 2 ≤ 4 * (1 - (t : ℝ)) := by nlinarith
    linarith
  · rw [abs_of_neg (lt_of_not_ge hnonneg)]
    have h1 : (1 + (t : ℝ)) * (1 - (t : ℝ)) ^ 2 ≤ 4 := by nlinarith
    have h2 : ((t : ℝ) - 1) ^ 2 * ((t : ℝ) + 1) ^ 2 ≤ 4 * (1 + (t : ℝ)) := by nlinarith
    linarith

private lemma exists_nextStage (m : ℕ) (s₀ : Stage) :
    ∃ s₁ : Stage, StageStep m s₀ s₁ := by
  obtain ⟨c', r, η, w, R, hr, hη, hw, hωc'_ne, hc'I, hc'2wI, ht0I, h3w_r,
      hL_le, hLt0, hL_win, hslope, hQ_w, hQ_geom, hQ_approx⟩ :=
    exists_good_perturbation s₀.x s₀.W_ne s₀.W_nn s₀.α_pos m
  let Q : ℝ[X] := s₀.W * R
  let P₁ : ℝ[X] := s₀.P + Q
  have hQ_zero : ∀ i : Fin (s₀.k + 1), Q.eval (s₀.x i : ℝ) = 0 := fun i => by
    simp [Q, s₀.W_zero i]
  have hP₁_eq : ∀ i : Fin (s₀.k + 1), P₁.eval (s₀.x i : ℝ) = s₀.P.eval (s₀.x i : ℝ) := fun i => by
    simp [P₁, hQ_zero i]
  have hinterp0 : ∀ j : Fin (s₀.k + 1), ∀ i : Fin (s₀.k + 1), i.1 ≤ j.1 →
      (s₀.p j).eval (s₀.x i : ℝ) = P₁.eval (s₀.x i : ℝ) := fun j i hij => by
    rw [hP₁_eq i]
    exact s₀.interp j i hij
  obtain ⟨g, hgend⟩ := greedyFinish s₀.inj s₀.deg hinterp0
  obtain ⟨hk3, hovershoot⟩ :=
    three_step_overshoot s₀.exact_last hr hη hw hωc'_ne hc'I hc'2wI ht0I h3w_r
      hL_le hLt0 hL_win hslope hQ_approx g hgend
  obtain ⟨W₁, α₁, hW₁_ne, hα₁, hW₁_nn, hW₁_zero, hW_shrink, hlock_new⟩ :=
    buildNextWeight g s₀.W_ne s₀.W_nn s₀.α_pos
  refine ⟨{
    P := P₁
    k := g.k
    x := g.x
    p := g.p
    W := W₁
    α := α₁
    hk1 := by have := s₀.hk1; omega
    inj := g.inj
    deg := g.deg
    interp := g.interp
    exact_last := hgend
    W_ne := hW₁_ne
    W_nn := hW₁_nn
    W_zero := hW₁_zero
    α_pos := hα₁
    lock := by
      intro j hj t
      by_cases hlt : j < s₀.k
      · have hpj : g.p ⟨j, by omega⟩ = s₀.p ⟨j, by omega⟩ := g.p_ext ⟨j, by omega⟩
        have hxj1 : g.x ⟨j + 1, by omega⟩ = s₀.x ⟨j + 1, by omega⟩ := g.x_ext ⟨j + 1, by omega⟩
        rw [hpj, hxj1, hP₁_eq ⟨j + 1, by omega⟩]
        have htri :
            |P₁.eval (t : ℝ) - (s₀.p ⟨j, by omega⟩).eval (t : ℝ)| ≤
              |s₀.P.eval (t : ℝ) - (s₀.p ⟨j, by omega⟩).eval (t : ℝ)| + |Q.eval (t : ℝ)| := by
          have hrew : P₁.eval (t : ℝ) - (s₀.p ⟨j, by omega⟩).eval (t : ℝ) =
              (s₀.P.eval (t : ℝ) - (s₀.p ⟨j, by omega⟩).eval (t : ℝ)) + Q.eval (t : ℝ) := by
            simp [P₁]; ring
          rw [hrew]
          exact abs_add_le _ _
        have hQw := hQ_w t
        have hWs := hW_shrink t
        have hOld := s₀.lock j hlt t
        linarith
      · exact hlock_new j (by omega) hj t
  }, {
    hk := hk3
    x_ext := fun j => g.x_ext j
    p_ext := fun j => g.p_ext j
    P_close_geom := fun t => by
      dsimp only [P₁, Q]
      rw [Polynomial.eval_add, add_sub_cancel_left]
      exact hQ_geom t
    P_close_weight := fun t => by
      dsimp only [P₁, Q]
      rw [Polynomial.eval_add, add_sub_cancel_left]
      exact hQ_w t
    W_shrink := hW_shrink
    overshoot := hovershoot
  }⟩

private noncomputable def stageSeq : ℕ → Stage
  | 0 => stage0
  | m + 1 => Classical.choose (exists_nextStage m (stageSeq m))

private lemma stageSeq_step (m : ℕ) : StageStep m (stageSeq m) (stageSeq (m + 1)) :=
  Classical.choose_spec (exists_nextStage m (stageSeq m))

private lemma stageSeq_k_mono {m n : ℕ} (hmn : m ≤ n) :
    (stageSeq m).k ≤ (stageSeq n).k := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep := (stageSeq_step k).hk
    change (stageSeq m).k ≤ (stageSeq (k + 1)).k
    omega

private lemma stageSeq_k_ge (m : ℕ) : m + 1 ≤ (stageSeq m).k := by
  induction m with
  | zero => exact stage0.hk1
  | succ m ih =>
    have hstep := (stageSeq_step m).hk
    omega

private lemma stageSeq_x_ext {m n : ℕ} (hmn : m ≤ n) (j : Fin ((stageSeq m).k + 1)) :
    (stageSeq n).x ⟨j.1, by have := stageSeq_k_mono hmn; omega⟩ = (stageSeq m).x j := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
    have h1 := (stageSeq_step r).x_ext ⟨j.1, by have := stageSeq_k_mono hmr; omega⟩
    exact h1.trans ih

private lemma stageSeq_p_ext {m n : ℕ} (hmn : m ≤ n) (j : Fin ((stageSeq m).k + 1)) :
    (stageSeq n).p ⟨j.1, by have := stageSeq_k_mono hmn; omega⟩ = (stageSeq m).p j := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
    have h1 := (stageSeq_step r).p_ext ⟨j.1, by have := stageSeq_k_mono hmr; omega⟩
    exact h1.trans ih

private lemma stageSeq_weight_bound {m n : ℕ} (hmn : m ≤ n) (t : I) :
    |(stageSeq n).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)| +
      (stageSeq n).α * (stageSeq n).W.eval (t : ℝ) ≤
      (stageSeq m).α * (stageSeq m).W.eval (t : ℝ) := by
  induction hmn with
  | refl => simp
  | @step r hmr ih =>
    have htri :
        |(stageSeq (r + 1)).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)| ≤
          |(stageSeq r).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)| +
            |(stageSeq (r + 1)).P.eval (t : ℝ) - (stageSeq r).P.eval (t : ℝ)| := by
      have hrew :
          (stageSeq (r + 1)).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ) =
            ((stageSeq r).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)) +
              ((stageSeq (r + 1)).P.eval (t : ℝ) - (stageSeq r).P.eval (t : ℝ)) := by ring
      rw [hrew]
      exact abs_add_le _ _
    have hPw := (stageSeq_step r).P_close_weight t
    have hWs := (stageSeq_step r).W_shrink t
    linarith

private noncomputable def stageFun (m : ℕ) : C(I, ℝ) :=
  ⟨fun t : I => (stageSeq m).P.eval (t : ℝ),
    (stageSeq m).P.continuous.comp continuous_subtype_val⟩

private lemma exists_limit_fun :
    ∃ f : C(I, ℝ),
      ∀ (m : ℕ) (t : I),
        |f t - (stageSeq m).P.eval (t : ℝ)| ≤ (stageSeq m).α * (stageSeq m).W.eval (t : ℝ) := by
  have hcauchy : CauchySeq stageFun := by
    refine cauchySeq_of_le_geometric_two (C := 2) fun m => ?_
    rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hstep := (stageSeq_step m).P_close_geom t
    have hnorm : ‖(stageFun m - stageFun (m + 1)) t‖ =
        |(stageSeq (m + 1)).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)| := by
      simp only [ContinuousMap.sub_apply, stageFun, ContinuousMap.coe_mk, Real.norm_eq_abs,
        abs_sub_comm]
    rw [hnorm]
    have hpow : (2 : ℝ) / 2 / 2 ^ m = (1 / 2 : ℝ) ^ m := by
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_div, one_div, inv_pow]
    linarith
  obtain ⟨f, hf⟩ := CompleteSpace.complete hcauchy
  have hf' : Tendsto stageFun atTop (nhds f) := hf
  refine ⟨f, fun m t => ?_⟩
  have hpt : Tendsto (fun n => (stageSeq n).P.eval (t : ℝ)) atTop (nhds (f t)) := by
    rw [Metric.tendsto_atTop] at hf' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf' ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1
    rw [Real.dist_eq]
    have h2 : ‖(stageFun n - f) t‖ ≤ ‖stageFun n - f‖ :=
      ContinuousMap.norm_coe_le_norm (stageFun n - f) t
    have h3 : ‖(stageFun n - f) t‖ = |(stageSeq n).P.eval (t : ℝ) - f t| := by
      simp [stageFun, Real.norm_eq_abs]
    linarith
  have hpt_abs :
      Tendsto (fun n => |(stageSeq n).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)|) atTop
        (nhds |f t - (stageSeq m).P.eval (t : ℝ)|) :=
    (hpt.sub_const _).abs
  have hev : ∀ᶠ n in atTop,
      |(stageSeq n).P.eval (t : ℝ) - (stageSeq m).P.eval (t : ℝ)| ≤
        (stageSeq m).α * (stageSeq m).W.eval (t : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨m, fun n hmn => ?_⟩
    have hwb := stageSeq_weight_bound hmn t
    have hnn : 0 ≤ (stageSeq n).α * (stageSeq n).W.eval (t : ℝ) :=
      mul_nonneg (le_of_lt (stageSeq n).α_pos) ((stageSeq n).W_nn t)
    linarith
  exact le_of_tendsto hpt_abs hev

private noncomputable def xGlobal (j : ℕ) : I :=
  (stageSeq j).x ⟨j, by have := stageSeq_k_ge j; omega⟩

private noncomputable def pGlobal (j : ℕ) : ℝ[X] :=
  (stageSeq j).p ⟨j, by have := stageSeq_k_ge j; omega⟩

private lemma xGlobal_eq (m j : ℕ) (hj : j ≤ (stageSeq m).k) :
    xGlobal j = (stageSeq m).x ⟨j, by omega⟩ := by
  let M := max m j
  have hm : m ≤ M := le_max_left m j
  have hjM : j ≤ M := le_max_right m j
  have h1 := stageSeq_x_ext hm ⟨j, by omega⟩
  have h2 := stageSeq_x_ext hjM ⟨j, by have := stageSeq_k_ge j; omega⟩
  exact h2.symm.trans h1

private lemma pGlobal_eq (m j : ℕ) (hj : j ≤ (stageSeq m).k) :
    pGlobal j = (stageSeq m).p ⟨j, by omega⟩ := by
  let M := max m j
  have hm : m ≤ M := le_max_left m j
  have hjM : j ≤ M := le_max_right m j
  have h1 := stageSeq_p_ext hm ⟨j, by omega⟩
  have h2 := stageSeq_p_ext hjM ⟨j, by have := stageSeq_k_ge j; omega⟩
  exact h2.symm.trans h1

end MO149431Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149431.main) := by
  intro hmain
  obtain ⟨f, hf_bound⟩ := MO149431Aux.exists_limit_fun
  have hf_node : ∀ (m j : ℕ), j ≤ (MO149431Aux.stageSeq m).k →
      f (MO149431Aux.xGlobal j) = (MO149431Aux.stageSeq m).P.eval (MO149431Aux.xGlobal j : ℝ) := by
    intro m j hj
    have hb := hf_bound m (MO149431Aux.xGlobal j)
    rw [MO149431Aux.xGlobal_eq m j hj, (MO149431Aux.stageSeq m).W_zero ⟨j, by omega⟩,
      mul_zero] at hb
    have h0 : |f (MO149431Aux.xGlobal j) -
        (MO149431Aux.stageSeq m).P.eval (MO149431Aux.xGlobal j : ℝ)| = 0 :=
      le_antisymm (by simpa [MO149431Aux.xGlobal_eq m j hj] using hb) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have hx_inj : Function.Injective MO149431Aux.xGlobal := by
    intro i j hij
    let M := max i j
    have hi : i ≤ (MO149431Aux.stageSeq M).k := by
      have := MO149431Aux.stageSeq_k_ge M; omega
    have hj : j ≤ (MO149431Aux.stageSeq M).k := by
      have := MO149431Aux.stageSeq_k_ge M; omega
    rw [MO149431Aux.xGlobal_eq M i hi, MO149431Aux.xGlobal_eq M j hj] at hij
    have hfin := (MO149431Aux.stageSeq M).inj hij
    exact congrArg Fin.val hfin
  have hmax0 : ∀ t : OMA.S_mo_149431.I, |f t| ≤ |f (MO149431Aux.xGlobal 0)| := by
    intro t
    have hnode0 : f (MO149431Aux.xGlobal 0) =
        MO149431Aux.stage0.P.eval (MO149431Aux.stage0.x ⟨0, by omega⟩ : ℝ) := by
      have h0le : 0 ≤ (MO149431Aux.stageSeq 0).k := by simp [MO149431Aux.stageSeq, MO149431Aux.stage0]
      rw [hf_node 0 0 h0le, MO149431Aux.xGlobal_eq 0 0 h0le]
      rfl
    rw [hnode0]
    have htri : |f t| ≤ |MO149431Aux.stage0.P.eval (t : ℝ)| +
        |f t - MO149431Aux.stage0.P.eval (t : ℝ)| := by
      have := abs_add_le (MO149431Aux.stage0.P.eval (t : ℝ)) (f t - MO149431Aux.stage0.P.eval (t : ℝ))
      simpa [add_sub_cancel] using this
    have hb0 : |f t - MO149431Aux.stage0.P.eval (t : ℝ)| ≤
        MO149431Aux.stage0.α * MO149431Aux.stage0.W.eval (t : ℝ) := by
      simpa [MO149431Aux.stageSeq] using hf_bound 0 t
    have hlock0 := MO149431Aux.stage0_lock0 t
    linarith
  have hinterp : ∀ k : ℕ, (MO149431Aux.pGlobal k).natDegree ≤ k ∧
      ∀ j ≤ k, (MO149431Aux.pGlobal k).eval (MO149431Aux.xGlobal j : ℝ) = f (MO149431Aux.xGlobal j) := by
    intro k
    have hk : k ≤ (MO149431Aux.stageSeq k).k := by
      have := MO149431Aux.stageSeq_k_ge k; omega
    constructor
    · rw [MO149431Aux.pGlobal_eq k k hk]
      exact (MO149431Aux.stageSeq k).deg ⟨k, by omega⟩
    · intro j hjk
      have hj : j ≤ (MO149431Aux.stageSeq k).k := by omega
      rw [hf_node k j hj, MO149431Aux.pGlobal_eq k k hk, MO149431Aux.xGlobal_eq k j hj]
      exact (MO149431Aux.stageSeq k).interp ⟨k, by omega⟩ ⟨j, by omega⟩ hjk
  have hgreedy : ∀ (k : ℕ) (t : OMA.S_mo_149431.I),
      |f t - (MO149431Aux.pGlobal k).eval (t : ℝ)| ≤
        |f (MO149431Aux.xGlobal (k + 1)) -
          (MO149431Aux.pGlobal k).eval (MO149431Aux.xGlobal (k + 1) : ℝ)| := by
    intro k t
    have hkm : k < (MO149431Aux.stageSeq k).k := by
      have := MO149431Aux.stageSeq_k_ge k; omega
    have hk1m : k + 1 ≤ (MO149431Aux.stageSeq k).k := by omega
    rw [hf_node k (k + 1) hk1m, MO149431Aux.pGlobal_eq k k (by omega),
      MO149431Aux.xGlobal_eq k (k + 1) hk1m]
    have htri :
        |f t - ((MO149431Aux.stageSeq k).p ⟨k, by omega⟩).eval (t : ℝ)| ≤
          |(MO149431Aux.stageSeq k).P.eval (t : ℝ) -
            ((MO149431Aux.stageSeq k).p ⟨k, by omega⟩).eval (t : ℝ)| +
          |f t - (MO149431Aux.stageSeq k).P.eval (t : ℝ)| := by
      have hrew : f t - ((MO149431Aux.stageSeq k).p ⟨k, by omega⟩).eval (t : ℝ) =
          ((MO149431Aux.stageSeq k).P.eval (t : ℝ) -
            ((MO149431Aux.stageSeq k).p ⟨k, by omega⟩).eval (t : ℝ)) +
          (f t - (MO149431Aux.stageSeq k).P.eval (t : ℝ)) := by ring
      rw [hrew]
      exact abs_add_le _ _
    have hb := hf_bound k t
    have hlock := (MO149431Aux.stageSeq k).lock k hkm t
    linarith
  obtain ⟨N, hN⟩ := hmain f MO149431Aux.xGlobal MO149431Aux.pGlobal hx_inj hmax0 hinterp hgreedy 1 one_pos
  let k : ℕ := (MO149431Aux.stageSeq N).k + 2
  have hk_ge : k ≥ N := by
    have := MO149431Aux.stageSeq_k_ge N
    dsimp [k]
    omega
  have hstepN := MO149431Aux.stageSeq_step N
  have hk1_le : k + 1 ≤ (MO149431Aux.stageSeq (N + 1)).k := by
    have := hstepN.hk
    dsimp [k]
    omega
  have hk_le : k ≤ (MO149431Aux.stageSeq (N + 1)).k := by omega
  have hlt1 := hN k hk_ge (MO149431Aux.xGlobal (k + 1))
  rw [hf_node (N + 1) (k + 1) hk1_le, MO149431Aux.pGlobal_eq (N + 1) k hk_le,
    MO149431Aux.xGlobal_eq (N + 1) (k + 1) hk1_le] at hlt1
  have hge10 : (10 : ℝ) ≤
      |(MO149431Aux.stageSeq (N + 1)).P.eval ((MO149431Aux.stageSeq (N + 1)).x ⟨k + 1, by omega⟩ : ℝ) -
        ((MO149431Aux.stageSeq (N + 1)).p ⟨k, by omega⟩).eval
          ((MO149431Aux.stageSeq (N + 1)).x ⟨k + 1, by omega⟩ : ℝ)| := by
    simpa [k] using hstepN.overshoot
  linarith
