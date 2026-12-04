import OMAReductions.R_Green16_zhao_question_R1_H2_R1

/-! A failed insertion into a Zhao-solution-free set gives a bounded linear equation. -/

open scoped BigOperators

namespace Zhao

private def weights : Fin 6 → ℤ := ![1, 2, 3, -1, -2, -3]

private def total (u : Fin 6 → ℕ) : ℤ := ∑ i, weights i * (u i : ℤ)

private def coefficient (u : Fin 6 → ℕ) (a : ℕ) : ℤ :=
  ∑ i, if u i = a then weights i else 0

private theorem total_tuple (x y z x' y' z' : ℕ) :
    total ![x, y, z, x', y', z'] =
      (x : ℤ) + 2 * y + 3 * z - ((x' : ℤ) + 2 * y' + 3 * z') := by
  simp [total, weights, Fin.sum_univ_succ]
  ring

private theorem coefficient_tuple (x y z x' y' z' a : ℕ) :
    coefficient ![x, y, z, x', y', z'] a = 0 ↔
      (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0) =
        (if x' = a then 1 else 0) + (if y' = a then 2 else 0) +
          (if z' = a then 3 else (0 : ℕ)) := by
  have cast_ite (p : Prop) [Decidable p] (n : ℕ) :
      ((if p then n else 0 : ℕ) : ℤ) = if p then (n : ℤ) else 0 := by
    split <;> simp
  have neg_ite (p : Prop) [Decidable p] (n : ℤ) :
      (if p then -n else 0) = -(if p then n else 0) := by
    split <;> simp
  rw [← Int.natCast_inj]
  simp [coefficient, weights, Fin.sum_univ_succ, cast_ite, neg_ite, Nat.cast_add]
  omega

private def replace (u : Fin 6 → ℕ) (t d : ℕ) (i : Fin 6) : ℕ :=
  if u i = t then d else u i

private def oldCoeff (u : Fin 6 → ℕ) (t : ℕ) (i : Fin 6) : ℤ :=
  if u i = t then 0 else weights i

private def oldTotal (u : Fin 6 → ℕ) (t : ℕ) : ℤ :=
  ∑ i, oldCoeff u t i * (u i : ℤ)

private theorem total_replace (u : Fin 6 → ℕ) (t d : ℕ) :
    total (replace u t d) = coefficient u t * (d : ℤ) + oldTotal u t := by
  simp only [total, coefficient, oldTotal, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : u i = t <;> simp [replace, oldCoeff, hi]

private theorem coefficient_replace (u : Fin 6 → ℕ) (t d a : ℕ) (ha : a ≠ t) :
    coefficient (replace u t d) a =
      coefficient u a + (if d = a then coefficient u t else 0) := by
  have move : (if d = a then coefficient u t else 0) =
      ∑ i : Fin 6, if d = a then (if u i = t then weights i else 0) else 0 := by
    by_cases hd : d = a <;> simp [coefficient, hd]
  rw [move]
  simp only [coefficient, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : u i = t <;> simp [replace, hi, Ne.symm ha]

private theorem coefficient_bounds (u : Fin 6 → ℕ) (t : ℕ) :
    -6 ≤ coefficient u t ∧ coefficient u t ≤ 6 := by
  have hlo : (∑ i : Fin 6, min (weights i) 0) ≤ coefficient u t := by
    apply Finset.sum_le_sum
    intro i _
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hhi : coefficient u t ≤ ∑ i : Fin 6, max (weights i) 0 := by
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  norm_num [weights, Fin.sum_univ_succ] at hlo hhi
  exact ⟨hlo, hhi⟩

private theorem oldCoeff_bounds (u : Fin 6 → ℕ) (t : ℕ) (i : Fin 6) :
    -6 ≤ oldCoeff u t i ∧ oldCoeff u t i ≤ 6 := by
  by_cases hi : u i = t
  · simp [oldCoeff, hi]
  · simp only [oldCoeff, if_neg hi]
    fin_cases i <;> norm_num [weights]

/-- A failed insertion into a nonempty Zhao-solution-free set determines the inserted value
by an integer equation involving at most five old values. -/
theorem insertion_equation {A : Finset ℕ} {t : ℕ} (hA : A.Nonempty)
    (hFree : Green16.ZhaoSolutionFree A) (ht : t ∉ A)
    (hBad : ¬ Green16.ZhaoSolutionFree (insert t A)) :
    ∃ w : Fin 5 → ↥A, ∃ c : Fin 5 → Fin 13, ∃ b : Fin 6,
      ((b.val + 1 : ℕ) : ℤ) * (t : ℤ) = ∑ i, ((c i).val - 6 : ℤ) * ((w i).val : ℤ) := by
  classical
  obtain ⟨d, hd⟩ := hA
  unfold Green16.ZhaoSolutionFree Green16.IsTrivialZhaoSolution at hBad
  push Not at hBad
  obtain ⟨x, hx, y, hy, z, hz, x', hx', y', hy', z', hz', heq, a, ha⟩ := hBad
  let u : Fin 6 → ℕ := ![x, y, z, x', y', z']
  have hu (i : Fin 6) : u i ∈ insert t A := by
    fin_cases i <;> assumption
  have hsum : total u = 0 := by
    rw [total_tuple, sub_eq_zero]
    exact_mod_cast heq
  have hnontrivial : coefficient u a ≠ 0 :=
    fun h => ha ((coefficient_tuple x y z x' y' z' a).mp h)
  have hreplace (i : Fin 6) : replace u t d i ∈ A := by
    rcases Finset.mem_insert.mp (hu i) with hi | hi
    · simpa [replace, hi] using hd
    · simpa [replace, ne_of_mem_of_not_mem hi ht] using hi
  have hsplit : 0 = coefficient u t * (t : ℤ) + oldTotal u t := by
    have hself : replace u t t = u := by
      funext i
      by_cases hi : u i = t <;> simp [replace, hi]
    simpa [hself, hsum] using total_replace u t t
  have hnonzero : coefficient u t ≠ 0 := by
    intro hcancel
    have hnew : total (replace u t d) = 0 := by
      rw [total_replace, hcancel, zero_mul, zero_add]
      simpa [hcancel] using hsplit.symm
    let v := replace u t d
    have hv : ![v 0, v 1, v 2, v 3, v 4, v 5] = v := by
      funext i
      fin_cases i <;> rfl
    have hnewEq : v 0 + 2 * v 1 + 3 * v 2 = v 3 + 2 * v 4 + 3 * v 5 := by
      have hvsum := total_tuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      rw [hv, hnew, eq_comm, sub_eq_zero] at hvsum
      exact_mod_cast hvsum
    have htriv := hFree (v 0) (hreplace 0) (v 1) (hreplace 1) (v 2) (hreplace 2)
      (v 3) (hreplace 3) (v 4) (hreplace 4) (v 5) (hreplace 5) hnewEq a
    have hvzero := (coefficient_tuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) a).mpr htriv
    rw [hv] at hvzero
    have hat : a ≠ t := by
      rintro rfl
      exact hnontrivial hcancel
    have hsame : coefficient v a = coefficient u a := by
      simp [v, coefficient_replace u t d a hat, hcancel]
    exact hnontrivial (hsame.symm.trans hvzero)
  obtain ⟨j, hj⟩ : ∃ j, u j = t := by
    by_contra! h
    exact hnonzero (by simp [coefficient, h])
  let k := coefficient u t
  let q := if 0 < k then k else -k
  let s : ℤ := if 0 < k then -1 else 1
  have hkBounds : -6 ≤ k ∧ k ≤ 6 := coefficient_bounds u t
  have hq : 1 ≤ q ∧ q ≤ 6 := by
    change k ≠ 0 at hnonzero
    dsimp [q]
    split <;> omega
  let b : Fin 6 := ⟨(q - 1).toNat, by omega⟩
  have hb : ((b.val + 1 : ℕ) : ℤ) = q := by
    change (((q - 1).toNat + 1 : ℕ) : ℤ) = q
    omega
  have hsolve : q * (t : ℤ) = s * oldTotal u t := by
    change 0 = k * (t : ℤ) + oldTotal u t at hsplit
    by_cases hk : 0 < k <;> simp [q, s, hk] <;> omega
  let w (i : Fin 5) : ↥A := ⟨replace u t d (j.succAbove i), hreplace (j.succAbove i)⟩
  let e (i : Fin 5) : ℤ := s * oldCoeff u t (j.succAbove i)
  have he (i : Fin 5) : -6 ≤ e i ∧ e i ≤ 6 := by
    have hi := oldCoeff_bounds u t (j.succAbove i)
    by_cases hk : 0 < k <;> simp [e, s, hk] <;> omega
  let c (i : Fin 5) : Fin 13 := ⟨(e i + 6).toNat, by have := he i; omega⟩
  have hc (i : Fin 5) : ((c i).val - 6 : ℤ) = e i := by
    have := he i
    change ((e i + 6).toNat : ℤ) - 6 = e i
    omega
  refine ⟨w, c, b, ?_⟩
  rw [hb, hsolve, oldTotal, Fin.sum_univ_succAbove _ j]
  simp only [oldCoeff, hj, if_pos, zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  by_cases hi : u (j.succAbove i) = t <;> simp [e, w, oldCoeff, replace, hi, mul_assoc]

end Zhao

/-! A maximal weighted-solution-free set encodes every excluded integer by five old labels. -/

namespace Zhao
open Finset Green16

private theorem singleton_free (x : ℕ) : ZhaoSolutionFree {x} := by
  simp [ZhaoSolutionFree, IsTrivialZhaoSolution]

theorem maximal_bound {N : ℕ} (hN : 0 < N)
    (block : ∀ (A : Finset ℕ), A.Nonempty → ZhaoSolutionFree A → ∀ t, t ∉ A →
      ¬ ZhaoSolutionFree (insert t A) → ∃ w : Fin 5 → ↥A, ∃ c : Fin 5 → Fin 13, ∃ b : Fin 6,
        (((b.val + 1 : ℕ) : ℤ) * t = ∑ i, ((c i).val - 6 : ℤ) * (w i).val)) :
    1 ≤ g N ∧ N ≤ (1+13^5*6) * (g N)^5 := by
  classical
  let I := Icc 1 N
  let family := I.powerset.filter ZhaoSolutionFree
  have hmem {A : Finset ℕ} : A ∈ family ↔ A ⊆ I ∧ ZhaoSolutionFree A := by simp [family]
  have hsingle : {1} ∈ family := hmem.mpr ⟨by simpa [I] using (show 1 ≤ N by omega), singleton_free 1⟩
  obtain ⟨A,hA,hmax⟩ := family.exists_max_image Finset.card ⟨_,hsingle⟩
  obtain ⟨hsub,hfree⟩ := hmem.mp hA
  have hpos : 1 ≤ A.card := by simpa using hmax _ hsingle
  have hne : A.Nonempty := card_pos.mp hpos
  have hle : A.card ≤ g N := le_csSup (s := {k : ℕ | ∃ S : Finset ℕ, S ⊆ I ∧ ZhaoSolutionFree S ∧ S.card = k})
    ⟨I.card,by rintro _ ⟨S,hS,_,rfl⟩; exact card_le_card hS⟩ ⟨A,hsub,hfree,rfl⟩
  let Code := (Fin 5 → ↥A) × (Fin 5 → Fin 13) × Fin 6
  let value (p : Code) : ℤ := (∑ i, ((p.2.1 i).val - 6 : ℤ) * (p.1 i).val) / (p.2.2.val + 1)
  have hcode (t : ↥I) (ht : t.val ∉ A) : ∃ p : Code, value p = t.val := by
    have hf : ¬ ZhaoSolutionFree (insert t.val A) := by
      intro hf
      have hm := hmax _ (hmem.mpr ⟨Finset.insert_subset t.property hsub,hf⟩)
      rw [card_insert_of_notMem ht] at hm
      omega
    obtain ⟨w,c,b,h⟩ := block A hne hfree t.val ht hf
    refine ⟨(w,c,b),?_⟩
    dsimp [value]
    push_cast at h
    rw [← h, Int.mul_ediv_cancel_left]
    omega
  let encode (t : ↥I) : ↥A ⊕ Code := if ht : t.val ∈ A then .inl ⟨t.val,ht⟩ else .inr (hcode t ht).choose
  let decode : ↥A ⊕ Code → ℤ := Sum.elim (fun a => a.val) value
  have hdecode (t : ↥I) : decode (encode t) = t.val := by
    dsimp [encode]
    split_ifs with ht
    · rfl
    · exact (hcode t ht).choose_spec
  have hinj : Function.Injective encode := by
    intro x y he
    exact Subtype.ext (Int.ofNat_inj.mp ((hdecode x).symm.trans ((congrArg decode he).trans (hdecode y))))
  have hc := Fintype.card_le_of_injective _ hinj
  simp [I,Code,Nat.card_Icc] at hc
  refine ⟨hpos.trans hle, hc.trans ?_⟩
  have hpow : A.card ≤ A.card^5 := Nat.le_self_pow (by decide) _
  have hb : A.card^5 ≤ (g N)^5 := Nat.pow_le_pow_left hle 5
  nlinarith

end Zhao

/-! Convert a fifth-power lower bound into seven of the integer accuracy targets. -/
namespace Zhao
open Green16 Filter

theorem initial_indices {C : ℕ} (hC : 1 ≤ C)
    (hg : ∀ N : ℕ, 0 < N → 1 ≤ g N ∧ N ≤ C * g N^5) (j : ℕ) (hj : j ≤ 6) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ g N ∧ N^(j+1) ≤ g N^(3*(j+1))*N^3 := by
  filter_upwards [eventually_ge_atTop (C*(C^4)^5+1)] with N hN
  have hpos : 0 < N := by omega
  obtain ⟨h1,hgN⟩ := hg N hpos
  have hlarge : C^4 ≤ g N := by
    by_contra! h
    have hbad := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.le 5)
    omega
  refine ⟨h1,?_⟩
  by_cases hsmall : j ≤ 2
  · exact (Nat.pow_le_pow_right hpos (by omega : j+1 ≤ 3)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos h1 _))
  have he : j+1 = (j-2)+3 := by omega
  have he' : 5*(j-2)+1 ≤ 3*(j+1) := by omega
  have hconst : C^(j-2) ≤ g N := (Nat.pow_le_pow_right hC (by omega : j-2 ≤ 4)).trans hlarge
  calc
    N^(j+1) = N^(j-2)*N^3 := by rw [he,pow_add]
    _ ≤ (C*g N^5)^(j-2)*N^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgN _)
    _ = C^(j-2)*g N^(5*(j-2))*N^3 := by rw [mul_pow,pow_mul]
    _ ≤ g N*g N^(5*(j-2))*N^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst)
    _ = g N^(5*(j-2)+1)*N^3 := by rw [pow_succ (g N) (5*(j-2)),Nat.mul_comm (g N)]
    _ ≤ g N^(3*(j+1))*N^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h1 he')

end Zhao

/-! Concrete bounds for the finite weighted-triple problem. -/
namespace Zhao
open Green16 Filter

theorem greedy_bound (N : ℕ) (hN : 0 < N) :
    1 ≤ g N ∧ N ≤ 2227759 * g N^5 :=
  maximal_bound hN (fun _ hA hf _ ht hbad => insertion_equation hA hf ht hbad)

theorem first_seven (j : ℕ) (hj : j ≤ 6) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ g N ∧ N^(j+1) ≤ g N^(3*(j+1))*N^3 :=
  initial_indices (by decide : 1 ≤ 2227759) greedy_bound j hj

end Zhao

theorem OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R1.H1 := Zhao.first_seven
