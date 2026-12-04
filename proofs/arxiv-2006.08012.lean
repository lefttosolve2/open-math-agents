import OMAStatements.S_arxiv_2006_08012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  classical
  intro n k μ P hP
  by_cases hk : k = 0
  · subst k
    have hcard :
        (Finset.univ.filter (fun j : Fin 0 → Fin n => P j ≠ 0)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      funext i
      exact Fin.elim0 i
    simpa using hcard
  by_cases hn : n = 0
  · subst n
    have hcard :
        (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      exact Fin.elim0 (a i)
    simpa using hcard
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let S : Finset (Fin k → Fin (m + 1)) :=
    Finset.univ.filter (fun j : Fin k → Fin (m + 1) => P j ≠ 0)
  change S.card ≤ (m + 1) * k - k + 1
  by_contra hcard
  have hlarge : k * m + 1 < S.card := by
    have heq : (m + 1) * k - k + 1 = k * m + 1 := by
      simp [Nat.succ_mul, Nat.mul_comm]
    omega
  let X := {j // j ∈ S}
  let L : (X → ℝ) →ₗ[ℝ] (((Fin k × Fin m) → ℝ) × ℝ) :=
    { toFun := fun x =>
        (fun p : Fin k × Fin m =>
            ∑ j : X, if j.1 p.1 = p.2.castSucc then x j else 0,
          ∑ j : X, x j)
      map_add' := by
        intro a b
        apply Prod.ext
        · funext p
          change (∑ j : X, if j.1 p.1 = p.2.castSucc then a j + b j else 0) =
            (∑ j : X, if j.1 p.1 = p.2.castSucc then a j else 0) +
              ∑ j : X, if j.1 p.1 = p.2.castSucc then b j else 0
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp
        · change (∑ j : X, (a j + b j)) = (∑ j : X, a j) + ∑ j : X, b j
          exact Finset.sum_add_distrib
      map_smul' := by
        intro c a
        apply Prod.ext
        · funext p
          change (∑ j : X, if j.1 p.1 = p.2.castSucc then c * a j else 0) =
            c * ∑ j : X, if j.1 p.1 = p.2.castSucc then a j else 0
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp
        · change (∑ j : X, c * a j) = c * ∑ j : X, a j
          rw [Finset.mul_sum] }
  have hL : ¬ Function.Injective L := by
    intro hinj
    have hle := L.finrank_le_finrank_of_injective hinj
    have hle' : S.card ≤ k * m + 1 := by
      simpa [X, Nat.mul_comm] using hle
    exact (Nat.not_le_of_lt hlarge) hle'
  have hex : ∃ x : X → ℝ, x ≠ 0 ∧ L x = 0 := by
    by_contra h
    apply hL
    intro a b hab
    have hz : a - b = 0 := by
      by_contra hab0
      apply h
      refine ⟨a - b, hab0, ?_⟩
      simp [hab]
    exact sub_eq_zero.mp hz
  obtain ⟨x, hx0, hxL⟩ := hex
  have hxcast (i : Fin k) (l : Fin m) :
      (∑ j : X, if j.1 i = l.castSucc then x j else 0) = 0 := by
    have h := congrFun (congrArg Prod.fst hxL) (i, l)
    simpa [L] using h
  have hxsum : (∑ j : X, x j) = 0 := by
    have h := congrArg Prod.snd hxL
    simpa [L] using h
  let w : (Fin k → Fin (m + 1)) → ℝ := fun j =>
    if hj : j ∈ S then x ⟨j, hj⟩ else 0
  have hsumS (f : (Fin k → Fin (m + 1)) → ℝ) :
      (∑ j : X, f j.1) = ∑ j ∈ S, f j := by
    simpa [X] using S.sum_coe_sort f
  have hsum_filter (q : (Fin k → Fin (m + 1)) → Prop) [DecidablePred q] :
      (∑ j : Fin k → Fin (m + 1) with q j, w j) =
        ∑ j : X, if q j.1 then x j else 0 := by
    let f : (Fin k → Fin (m + 1)) → ℝ := fun a => if q a then w a else 0
    have h1 : (∑ j : Fin k → Fin (m + 1) with q j, w j) = ∑ a, f a := by
      simp [f, Finset.sum_filter]
    have h2 : (∑ a, f a) = ∑ a ∈ S, f a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro a hauniv haS
      simp [f, w, haS]
    have h3 : (∑ a ∈ S, f a) = ∑ a : X, if q a.1 then x a else 0 := by
      rw [← hsumS f]
      apply Finset.sum_congr rfl
      intro a ha
      simp [f, w, a.2]
    exact h1.trans (h2.trans h3)
  have hw_total : (∑ a, w a) = 0 := by
    calc
      (∑ a, w a) = ∑ a : X, x a := by
        simpa using hsum_filter (fun _ => True)
      _ = 0 := hxsum
  have hwcast (i : Fin k) (l : Fin m) :
      (∑ a : Fin k → Fin (m + 1) with a i = l.castSucc, w a) = 0 := by
    calc
      (∑ a : Fin k → Fin (m + 1) with a i = l.castSucc, w a) =
          ∑ a : X, if a.1 i = l.castSucc then x a else 0 :=
        hsum_filter (fun a => a i = l.castSucc)
      _ = 0 := hxcast i l
  have hpartition (i : Fin k) :
      (∑ l : Fin (m + 1),
        ∑ a : Fin k → Fin (m + 1) with a i = l, w a) = ∑ a, w a := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [eq_comm]
  have hwlast (i : Fin k) :
      (∑ a : Fin k → Fin (m + 1) with a i = Fin.last m, w a) = 0 := by
    have h := (hpartition i).trans hw_total
    rw [Fin.sum_univ_castSucc] at h
    simpa [hwcast] using h
  have hw_marg (i : Fin k) (l : Fin (m + 1)) :
      (∑ a : Fin k → Fin (m + 1) with a i = l, w a) = 0 := by
    induction l using Fin.lastCases with
    | last => exact hwlast i
    | cast l => exact hwcast i l
  have hPpos (a : Fin k → Fin (m + 1)) (ha : a ∈ S) : 0 < P a := by
    have ha0 : P a ≠ 0 := (Finset.mem_filter.mp ha).2
    exact lt_of_le_of_ne (hP.1.1 a) (Ne.symm ha0)
  let A : ℝ := ∑ a : X, |w a.1| / P a.1
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro a ha
    exact div_nonneg (abs_nonneg _) (hP.1.1 a.1)
  let ε : ℝ := (A + 1)⁻¹
  have hA1 : 0 < A + 1 := by linarith
  have hε : 0 < ε := inv_pos.mpr hA1
  have hεprod : ε * (A + 1) = 1 := by
    dsimp [ε]
    exact inv_mul_cancel₀ (ne_of_gt hA1)
  have hεA : ε * A < 1 := by
    nlinarith
  have heps_bound (a : Fin k → Fin (m + 1)) (ha : a ∈ S) :
      |ε * w a| < P a := by
    let aX : X := ⟨a, ha⟩
    have hp : 0 < P a := hPpos a ha
    have hratio : |w a| / P a ≤ A := by
      have h := Finset.single_le_sum
        (f := fun t : X => |w t.1| / P t.1)
        (fun t _ => div_nonneg (abs_nonneg _) (hP.1.1 t.1))
        (Finset.mem_univ aX)
      simpa [A, aX] using h
    have hmul : |w a| ≤ A * P a := (div_le_iff₀ hp).mp hratio
    have hlt : ε * |w a| < P a := by
      calc
        ε * |w a| ≤ ε * (A * P a) := mul_le_mul_of_nonneg_left hmul hε.le
        _ = (ε * A) * P a := by ring
        _ < 1 * P a := mul_lt_mul_of_pos_right hεA hp
        _ = P a := one_mul _
    simpa only [abs_mul, abs_of_pos hε] using hlt
  let Q1 : (Fin k → Fin (m + 1)) → ℝ := fun a => P a + ε * w a
  let Q2 : (Fin k → Fin (m + 1)) → ℝ := fun a => P a - ε * w a
  have hQ1 : Q1 ∈ S_arxiv_2006_08012.transportPolytope μ := by
    refine ⟨?_, ?_⟩
    · intro a
      change 0 ≤ P a + ε * w a
      by_cases ha : a ∈ S
      · have hlo := (abs_lt.mp (heps_bound a ha)).1
        linarith
      · simpa [w, ha] using hP.1.1 a
    · intro i l
      change (∑ a : Fin k → Fin (m + 1) with a i = l, (P a + ε * w a)) = μ i l
      have hPmarg :
          (∑ a : Fin k → Fin (m + 1) with a i = l, P a) = μ i l :=
        hP.1.2 i l
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPmarg, hw_marg i l]
      simp
  have hQ2 : Q2 ∈ S_arxiv_2006_08012.transportPolytope μ := by
    refine ⟨?_, ?_⟩
    · intro a
      change 0 ≤ P a - ε * w a
      by_cases ha : a ∈ S
      · have hhi := (abs_lt.mp (heps_bound a ha)).2
        linarith
      · simpa [w, ha] using hP.1.1 a
    · intro i l
      change (∑ a : Fin k → Fin (m + 1) with a i = l, (P a - ε * w a)) = μ i l
      have hPmarg :
          (∑ a : Fin k → Fin (m + 1) with a i = l, P a) = μ i l :=
        hP.1.2 i l
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hPmarg, hw_marg i l]
      simp
  have hmid : midpoint ℝ Q1 Q2 = P := by
    rw [midpoint_eq_smul_add]
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, Q1, Q2, smul_eq_mul]
    norm_num [invOf_eq_inv] <;> ring
  have hseg : P ∈ openSegment ℝ Q1 Q2 := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← hmid, midpoint_eq_smul_add]
    norm_num [invOf_eq_inv]
  have hQ1P : Q1 = P := hP.2 hQ1 hQ2 hseg
  have hQ2P : Q2 = P := by
    apply hP.2 hQ2 hQ1
    rw [openSegment_symm]
    exact hseg
  have hEq : Q1 = Q2 := hQ1P.trans hQ2P.symm
  have hwzero : w = 0 := by
    funext a
    have heq := congrFun hEq a
    change P a + ε * w a = P a - ε * w a at heq
    have hz : ε * w a = 0 := by linarith
    rcases mul_eq_zero.mp hz with hzero | hzero
    · exact (hε.ne' hzero).elim
    · exact hzero
  apply hx0
  funext a
  have ha := congrFun hwzero a.1
  simpa [w, a.2] using ha
