import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.OfFn

/-! Extract a polynomial relation by counting the first dependent row of a tuple. -/

open scoped Classical
open Finset

private lemma encodeFunctional (d : ℕ)
    (L : ((Fin (d+1) × Fin 3) → ℝ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ p : Fin 3 → Polynomial ℝ, (p 2 ≠ 0 ∨ p 1 ≠ 0 ∨ p 0 ≠ 0) ∧
      (∀ j, (p j).natDegree ≤ d) ∧ ∀ x y : ℝ,
      L (fun j => x ^ j.1.val * y ^ j.2.val) =
        (p 2).eval x * y^2 + (p 1).eval x * y + (p 0).eval x := by
  classical
  let c := fun j : Fin (d+1) × Fin 3 => L (Pi.single j 1)
  let p := fun b : Fin 3 => Polynomial.ofFn (d+1) (fun i => c (i,b))
  have expand (v : (Fin (d+1) × Fin 3) → ℝ) : L v = ∑ j, v j * c j := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    apply sum_congr rfl
    intro j _
    change L (Pi.single j (v j)) = v j • L (Pi.single j 1)
    rw [← map_smul]
    congr 1
    ext t
    by_cases h : j = t <;> simp [h]
  refine ⟨p, ?_, fun j => Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _), ?_⟩
  · by_contra! h
    apply hL
    apply LinearMap.ext
    intro v
    rw [expand]
    apply sum_eq_zero
    rintro ⟨i,b⟩ _
    have hb : p b = 0 := by fin_cases b <;> simp_all
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff i.val) hb
    simp [p, i.isLt] at hc
    simp [hc]
  · intro x y
    rw [expand, Fintype.sum_prod_type, Finset.sum_comm]
    simp [p, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Fin.sum_univ_three, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    <;> ring

private lemma countTuples {A J : Type} [Fintype A] [Nonempty A] [Fintype J]
    (v : A → J → ℝ) (m : ℝ) (hm : 0 < m)
    (cap : ∀ L : (J → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 →
      ((univ.filter (fun x => L (v x) = 0)).card : ℝ) < m) :
    ∀ n : ℕ, n ≤ Fintype.card J → 0 < n →
    ((univ.filter (fun u : Fin n → A => ¬ LinearIndependent ℝ (v ∘ u))).card : ℝ) *
      Fintype.card A < n * m * (Fintype.card A : ℝ)^n := by
  classical
  let N : ℝ := Fintype.card A
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := A))
  let B := fun n (u : Fin n → A) => if LinearIndependent ℝ (v ∘ u) then (0:ℝ) else 1
  have count (n : ℕ) : (∑ u, B n u) =
      ((univ.filter (fun u : Fin n → A => ¬ LinearIndependent ℝ (v ∘ u))).card : ℝ) := by
    simp only [B, ← Finset.sum_boole (R := ℝ), ite_not]
  intro n hn hp
  suffices H : ∀ t : ℕ, t ≤ Fintype.card J → 0 < t →
      (∑ u, B t u) * N < t * m * N^t by
    simpa only [count, N] using H n hn hp
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht _
    have prev : (∑ u, B t u) * N ≤ t * m * N^t := by
      by_cases hz : t = 0
      · subst t
        simp [B]
      · exact (ih (by omega) (by omega)).le
    have fiber (u : Fin t → A) :
        (∑ x : A, B (t+1) (Fin.cons x u)) < B t u * N + m := by
      let S := Submodule.span ℝ (Set.range (v ∘ u))
      have proper : S < ⊤ := lt_top_iff_ne_top.mpr (by
        intro eqn
        have h := finrank_le_of_span_eq_top eqn
        simp at h
        omega)
      obtain ⟨L,hL,hker⟩ := S.exists_le_ker_of_lt_top proper
      have comp (x : A) : v ∘ Fin.cons x u = Fin.cons (v x) (v ∘ u) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      by_cases hu : LinearIndependent ℝ (v ∘ u)
      · simp only [B, comp, linearIndependent_finCons, hu, true_and, if_true,
          zero_mul, zero_add, ite_not]
        apply lt_of_le_of_lt _ (cap L hL)
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hker (Finset.mem_filter.mp hx).2⟩)
      · simpa [B, comp, linearIndependent_finCons, hu, N] using hm
    have rearrange : (∑ w, B (t+1) w) = ∑ u, ∑ x, B (t+1) (Fin.cons x u) := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun z : A × (Fin t → A) => B (t+1) (Fin.cons z.1 z.2))]
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t+1) => A)) _ _ (fun _ => rfl)).symm
    have step := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun u _ => fiber u)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at step
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at step
    rw [rearrange]
    calc
      _ < ((∑ u, B t u) * N + N^t * m) * N := mul_lt_mul_of_pos_right step hN
      _ ≤ (t * m * N^t + N^t * m) * N := by gcongr
      _ = _ := by push_cast; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro d a ha T f bad
  let k := 3 * (d+1)
  let m := (a / (k : ℝ)) * T.card
  by_cases hT : T.Nonempty
  · let : Nonempty ↥T := hT.to_subtype
    have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hN : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    have hm : 0 < m := mul_pos (div_pos ha hk) hN
    let v := fun (x : ↥T) (j : Fin (d+1) × Fin 3) => (x : ℝ)^j.1.val * (f x)^j.2.val
    by_contra no
    have cap (L : ((Fin (d+1) × Fin 3) → ℝ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
        ((univ.filter (fun x => L (v x) = 0)).card : ℝ) < m := by
      obtain ⟨p, hn, hd, he⟩ := encodeFunctional d L hL
      by_contra! many
      apply no
      refine ⟨p 2,p 1,p 0,hn,hd 2,hd 1,hd 0,many.trans ?_⟩
      exact_mod_cast Finset.card_le_card_of_injOn (fun x : ↥T => x.val)
        (fun x hx => Finset.mem_filter.mpr ⟨x.property, (he x (f x)).symm.trans (show L (v x) = 0 from (Finset.mem_filter.mp hx).2)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have hc := countTuples v m hm cap k (by simp [k, Nat.mul_comm]) (by dsimp [k]; omega)
    simp only [Fintype.card_coe] at hc
    change a * (T.card : ℝ)^k ≤ _ at bad
    have hb := mul_le_mul_of_nonneg_right bad hN.le
    have eqn : (k : ℝ) * m * (T.card : ℝ)^k = a * (T.card : ℝ)^k * T.card := by
      dsimp [m]
      field_simp
    exact (not_lt_of_ge hb) (eqn ▸ hc)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact ⟨1,0,0,by simp,by simp,by simp,by simp,by simp⟩
