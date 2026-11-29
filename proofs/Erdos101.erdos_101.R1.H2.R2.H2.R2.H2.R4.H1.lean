import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @k-sandhu
-- Bezout bound on a line: restrict G to the parametrized line t -> t • (b - a) + a.

open EuclideanGeometry Finset
open scoped Affine Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1
  intro G S a b _ hne
  have hline : ∀ p : ℝ², p ∈ line[ℝ, a, b] → ∃ t : ℝ, p = t • (b - a) + a := by
    intro p hp
    rw [← vsub_vadd p a, vadd_left_mem_affineSpan_pair] at hp
    obtain ⟨t, ht⟩ := hp
    refine ⟨t, ?_⟩
    have ht' : t • (b - a) = p - a := ht
    rw [ht', sub_add_cancel]
  let φ : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
  let P : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C φ G
  have hcoord : ∀ (t : ℝ) (i : Fin 2), (φ i).eval t = (t • (b - a) + a) i := by
    intro t i
    simp only [φ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have heval : ∀ t : ℝ, P.eval t = MvPolynomial.eval (fun i => (t • (b - a) + a) i) G := by
    intro t
    change (MvPolynomial.eval₂ Polynomial.C φ G).eval t =
      MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => (t • (b - a) + a) i) G
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [RingHom.id_apply, Polynomial.eval_pow, hcoord]
  have hφ_deg : ∀ i : Fin 2, (φ i).natDegree ≤ 1 := by
    intro i
    dsimp only [φ]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_C]
    simp only [Nat.zero_max]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have hdeg : P.natDegree ≤ G.totalDegree := by
    change (MvPolynomial.eval₂ Polynomial.C φ G).natDegree ≤ G.totalDegree
    rw [MvPolynomial.eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ d.support, ((φ i) ^ d i).natDegree
        ≤ ∑ i ∈ d.support, d i * (φ i).natDegree :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ d.support, d i :=
          Finset.sum_le_sum fun i _ => by
            calc d i * (φ i).natDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hφ_deg i)
              _ = d i := mul_one _
      _ ≤ G.totalDegree := MvPolynomial.le_totalDegree hd
  have hPne : P ≠ 0 := by
    obtain ⟨p0, hp0_line, hp0_ne⟩ := hne
    obtain ⟨t0, rfl⟩ := hline p0 hp0_line
    intro hP0
    have h0 := heval t0
    rw [hP0, Polynomial.eval_zero] at h0
    exact hp0_ne h0.symm
  let F : Finset ℝ² :=
    S.filter (fun p => p ∈ line[ℝ, a, b] ∧ MvPolynomial.eval (fun i => p i) G = 0)
  let tOf : ℝ² → ℝ :=
    fun p => if h : p ∈ line[ℝ, a, b] then Classical.choose (hline p h) else 0
  have htOf_eq : ∀ p ∈ F, p = (tOf p) • (b - a) + a := by
    intro p hp
    have hp_line : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp hp).2.1
    dsimp only [tOf]
    rw [dif_pos hp_line]
    exact Classical.choose_spec (hline p hp_line)
  have hmaps : Set.MapsTo tOf (F : Set ℝ²) (P.roots.toFinset : Set ℝ) := by
    intro p hp
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    have hp_zero : MvPolynomial.eval (fun i => p i) G = 0 := (Finset.mem_filter.mp hpF).2.2
    have hroot : P.IsRoot (tOf p) := by
      rw [Polynomial.IsRoot, heval, ← htOf_eq p hpF]
      exact hp_zero
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hroot))
  have hinj : Set.InjOn tOf (F : Set ℝ²) := by
    intro p₁ hp₁ p₂ hp₂ ht
    have h1 := htOf_eq p₁ (Finset.mem_coe.mp hp₁)
    have h2 := htOf_eq p₂ (Finset.mem_coe.mp hp₂)
    rw [h1, h2, ht]
  calc F.card
      ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn tOf hmaps hinj
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ G.totalDegree := hdeg
