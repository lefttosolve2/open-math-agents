import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2
/- References:
Open Math Agents, Erdos1052Cutoff dyadic_fiber, smooth_tail and high_product, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean
Open Math Agents, Erdos1052C7 geometric and smooth reciprocal estimates, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean
Open Math Agents, path_bound and B_step, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean
Open Math Agents, subproducts and squarefree quotient lemmas from the z = 23 frontier proof, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R3.H2.R1.H1.lean
-/
namespace Gap
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

private theorem geom_tail (J : Finset ℕ) (m : ℕ) (lo : ∀ j ∈ J, m ≤ j) :
    ∑ j ∈ J, (1 / 2 : ℚ)^j ≤ 2 * (1 / 2 : ℚ)^m := by
  let M := J.sup id + 1
  have sub : J ⊆ Finset.Ico m M := fun j hj ↦ Finset.mem_Ico.mpr
    ⟨lo j hj, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  calc
    _ ≤ ∑ j ∈ Finset.Ico m M, (1 / 2 : ℚ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)
    _ ≤ (1 / 2 : ℚ)^m / (1 - 1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

private def oddPart (q : ℕ) := (q+1) / 2^(q+1).factorization 2

private theorem exp_eq {q u : ℕ} (h : oddPart q = u) :
    2^(q+1).factorization 2 * u = q+1 := by
  rw [← h]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

theorem dyadic_fiber (L : Finset ℕ) {u X : ℕ} (u0 : 0 < u) (X0 : 0 < X)
    (shape : ∀ q ∈ L, oddPart q = u ∧ X < q ∧ 2 ∣ q+1) :
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / (X : ℚ) ∧
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 1 / (u : ℚ) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [div_nonneg, Nat.cast_nonneg]
  let k := fun q : ℕ ↦ (q+1).factorization 2
  let J := L.image k
  have hJ : J.Nonempty := hL.image _
  let m := J.min' hJ
  have hm : m ∈ J := J.min'_mem _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
  have ev : 2^m*u = v+1 := he ▸ exp_eq (shape v hv).1
  have evq : (2 : ℚ)^m*u = (v : ℚ)+1 := by exact_mod_cast ev
  have vX : (X : ℚ) ≤ v+1 := by exact_mod_cast (show X ≤ v+1 by have := (shape v hv).2.1; omega)
  have m1 : 1 ≤ m := he ▸ Nat.prime_two.factorization_pos_of_dvd (by omega) (shape v hv).2.2
  have u2 : 2*u ≤ v+1 := by
    rw [← ev]
    exact Nat.mul_le_mul_right _ (show 2^1 ≤ 2^m from Nat.pow_le_pow_right (by decide) m1)
  have uq : (0 : ℚ) < u := by exact_mod_cast u0
  have Xq : (0 : ℚ) < X := by exact_mod_cast X0
  have u2q : 2*(u : ℚ) ≤ v+1 := by exact_mod_cast u2
  have inj : Set.InjOn k (↑L : Set ℕ) := by
    intro x hx y hy hxy
    have ex := exp_eq (shape x hx).1
    have ey := exp_eq (shape y hy).1
    change (x+1).factorization 2 = (y+1).factorization 2 at hxy
    rw [hxy] at ex
    omega
  have bound : ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / ((v : ℚ)+1) := by
    calc
      _ = ∑ q ∈ L, (1 / 2 : ℚ)^(k q) * (1 / (u : ℚ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        have h : (2 : ℚ)^(k q)*u = (q : ℚ)+1 := by exact_mod_cast exp_eq (shape q hq).1
        rw [one_div_pow, ← h]
        ring
      _ = (∑ j ∈ J, (1 / 2 : ℚ)^j) * (1 / (u : ℚ)) := by
        rw [Finset.sum_mul, Finset.sum_image inj]
      _ ≤ (2 * (1 / 2 : ℚ)^m) * (1 / (u : ℚ)) :=
        mul_le_mul_of_nonneg_right (geom_tail J m (fun j hj ↦ J.min'_le j hj)) (by positivity)
      _ = _ := by rw [one_div_pow, ← evq]; ring
  exact ⟨bound.trans (div_le_div_of_nonneg_left (by norm_num) Xq vX),
    bound.trans ((div_le_div_iff₀ (by positivity) uq).mpr (by linarith))⟩

private def Supported (S : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S

theorem smooth_tail (L S D : Finset ℕ) {X : ℕ} (hX : 2 ≤ X)
    (hs : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hL : ∀ q ∈ L, X < q ∧ 2 ∣ q+1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) :
    ∑ q ∈ L, 2 / ((q : ℚ)-1) ≤
      4 * ((D.card : ℚ)*(2 / X) +
        (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ))) := by
  classical
  let U := L.image oddPart ∪ D
  have dsub : D ⊆ U := Finset.subset_union_right
  have maps (q) (hq : q ∈ L) : oddPart q ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have supp (u) (hu : u ∈ U) : Supported S u := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      have neq : q+1 ≠ 0 := by omega
      refine ⟨(Nat.ordCompl_pos 2 neq).ne', fun r hr hd ↦ ?_⟩
      exact (hL q hq).2.2 r hr (fun eq ↦ by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two neq hd)
        (hd.trans (Nat.ordCompl_dvd _ _))
    · exact hD u hu
  let F := fun u : ℕ ↦ ∑ q ∈ L.filter (fun q ↦ oddPart q = u), 1/((q : ℚ)+1)
  have fiber (u) (hu : u ∈ U) : F u ≤ 2/(X : ℚ) ∧ F u ≤ 1/(u : ℚ) :=
    dyadic_fiber _ (Nat.pos_of_ne_zero (supp u hu).1) (by omega) (fun q hq ↦ by
      obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
      exact ⟨he,(hL _ hqL).1,(hL _ hqL).2.1⟩)
  have small : ∑ u ∈ D, F u ≤ (D.card : ℚ)*(2 / X) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul D F (2/(X : ℚ))
      (fun u hu ↦ (fiber u (dsub hu)).1)
  have large : ∑ u ∈ U \ D, F u ≤
      ∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ) := by
    refine (Finset.sum_le_sum (fun u hu ↦ (fiber u (Finset.sdiff_subset hu)).2)).trans ?_
    rw [Finset.sum_sdiff_eq_sub dsub]
    exact sub_le_sub_right (smooth_recip S hs U supp) _
  have total : ∑ q ∈ L, 1/((q : ℚ)+1) ≤ (D.card : ℚ)*(2/X) +
      (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    change ∑ u ∈ U, F u ≤ _
    rw [← Finset.sum_sdiff (f := F) dsub]
    linarith
  calc
    _ ≤ ∑ q ∈ L, 4 * (1 / ((q : ℚ)+1)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := (hL _ hq).1; omega)
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ = 4 * ∑ q ∈ L, 1 / ((q : ℚ)+1) := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith

private def tailMass (S D : Finset ℕ) (N X : ℕ) : ℚ :=
  (N : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
    (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)))

theorem high_product {P S D C : Finset ℕ} {X : ℕ}
    (hX : 2 ≤ X) (hS : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p+1 → c ∣ q+1 → p=q)
    (low : ∀ q ∈ P, q ≤ X → q ∈ C)
    (mass : tailMass S D C.card X < 1) :
    ∏ q ∈ P.filter (fun q ↦ X < q), (1+1/(q : ℚ)) ≤
      1/(1-tailMass S D C.card X) := by
  classical
  obtain ⟨g,hg⟩ := exists_child S
  let H := P.filter (fun q ↦ X < q)
  let R := H.filter (fun q ↦ g q ∉ H)
  have memP {q} (hq : q ∈ H) : q ∈ P := (Finset.mem_filter.mp hq).1
  have isprime {q} (hq : q ∈ H) := hP q (memP hq)
  have nonone {q} (hq : g q ∈ H) : g q ≠ 1 := (isprime hq).1.ne_one
  have edge {q} (hq : q ∈ H) (h : g q ≠ 1) : g q ∈ P := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact closed _ hr h2 hs _ (memP hq) (hg q).1
  have inj {q q'} (hq : q ∈ H) (hq' : q' ∈ H) (h : g q ≠ 1) (he : g q = g q') :
      q = q' := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact unique _ hr h2 hs q (memP hq) q' (memP hq') (hg q).1 (he ▸ (hg q').1)
  have twice {q} (hq : q ∈ H) (hc : g q ∈ H) : 2*g q ≤ q+1 :=
    two_mul_le (isprime hc).1 (isprime hc).2 (isprime hq).1 (isprime hq).2 (hg q).1
  let β := fun q : ℕ ↦ ((q : ℚ)+1)/((q : ℚ)-1)
  have path : ∏ q ∈ H, (1+1/(q : ℚ)) ≤ ∏ q ∈ R, β q :=
    path_bound g β H.card H rfl (fun _ h ↦ (isprime h).1.pos)
      (fun q h hc ↦ by have := twice h hc; have := (isprime hc).1.two_le; omega)
      (fun _ h _ h' hc he ↦ inj h h' (nonone hc) he)
      (fun _ h ↦ one_add_le_B (isprime h).1.two_le)
      (fun _ h hc ↦ B_step (isprime hc).1.two_le (twice h hc))
  let w := fun q : ℕ ↦ 2/((q : ℚ)-1)
  let T := R.filter (fun q ↦ g q ≠ 1)
  let L := R.filter (fun q ↦ ¬g q ≠ 1)
  have rH {q} (h : q ∈ R) : q ∈ H := (Finset.mem_filter.mp h).1
  have size : T.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q h
      obtain ⟨hr,hn⟩ := Finset.mem_filter.mp h
      have hp := edge (rH hr) hn
      have out : g q ∉ H := (Finset.mem_filter.mp hr).2
      exact low _ hp (by by_contra! hlt; exact out (Finset.mem_filter.mpr ⟨hp,hlt⟩))
    · intro q h q' h' he
      exact inj (rH (Finset.mem_filter.mp h).1) (rH (Finset.mem_filter.mp h').1)
        (Finset.mem_filter.mp h).2 he
  have large {q} (hq : q ∈ R) : X < q := (Finset.mem_filter.mp (rH hq)).2
  have Xpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
  have ws : ∑ q ∈ T, w q ≤ (C.card : ℚ)*(2/X) := by
    calc
      _ ≤ T.card • (2/(X : ℚ)) := Finset.sum_le_card_nsmul _ _ _ (fun q hq ↦ by
        have hn : X+1 ≤ q := large (Finset.mem_filter.mp hq).1
        have hh : (X : ℚ)+1 ≤ q := by exact_mod_cast hn
        exact div_le_div_of_nonneg_left (by norm_num) Xpos (by linarith))
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have wl := smooth_tail L S D hX hS hD (fun q hq ↦ by
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hq
    have odd := (isprime (rH hr)).1.eq_two_or_odd.resolve_left (isprime (rH hr)).2
    exact ⟨large hr, by omega, (hg q).2.1 (not_not.mp he)⟩)
  have sumBound : ∑ q ∈ R, w q ≤ tailMass S D C.card X := by
    have he := Finset.sum_filter_add_sum_filter_not R (fun q ↦ g q ≠ 1) w
    change ∑ q ∈ T, w q + ∑ q ∈ L, w q = _ at he
    unfold tailMass
    change ∑ q ∈ L, w q ≤ _ at wl
    linarith
  have pos {q} (hq : q ∈ R) : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by have := large hq; omega)
  have wn (q) (hq : q ∈ R) : 0 ≤ w q := div_nonneg (by norm_num) (by linarith [pos hq])
  have eq : ∏ q ∈ R, β q = ∏ q ∈ R, (1+w q) := by
    apply Finset.prod_congr rfl
    intro q hq
    dsimp [β,w]
    field_simp [ne_of_gt (sub_pos.mpr (pos hq))]
    ring
  have prod0 : 0 ≤ ∏ q ∈ R, (1+w q) :=
    Finset.prod_nonneg fun q hq ↦ by linarith [wn q hq]
  refine path.trans ?_
  rw [eq,le_div_iff₀ (by linarith : 0 < 1-tailMass S D C.card X)]
  have hs := one_sub_sum_mul_prod_le R w wn
  nlinarith [mul_nonneg (sub_nonneg.mpr sumBound) prod0]

end Gap
namespace Gap
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
def big : ℕ := 67280421310721

structure Data (s : ℕ) (P : Finset ℕ) : Prop where
  small : s = 274177 ∨ s = 137089
  spec : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  closure : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ P ∨ c=s ∨ c=big
  sq : ∀ p ∈ P, ∀ c ∈ P, ¬ c^2 ∣ p+1
  uniq : ∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  block : ∀ p ∈ P, 274177 ∈ P → ¬274177 ∣ p+1
  below : (∏ p ∈ P, (1+1/(p:ℚ))) < 2
  above : (2:ℚ) ≤ (1+1/(2:ℚ)^64)*(1+1/(s:ℚ)^4)*(1+1/(big:ℚ)^4)*(∏ p ∈ P,(1+1/(p:ℚ)))

def State (P : Finset ℕ) (xs slots : List ℕ) (last : ℕ) : Prop :=
  xs.Nodup ∧ (∀ x ∈ xs, x ∈ P) ∧ (∀ p ∈ P, p ∉ xs → last < p) ∧
  (∀ c ∈ slots, c ∈ P) ∧
  (∀ p ∈ P, p ∉ xs → ∀ c ∈ xs, c ∣ p+1 → c ∈ slots)

def grow (q : ℕ) (slots : List ℕ) := q :: slots.filter (fun c => (q+1)%c != 0)

theorem advance {s P xs slots last q} (C : Data s P) (h : State P xs slots last)
    (hq : q ∈ P) (newq : q ∉ xs)
    (least : ∀ p ∈ P, p ∉ xs → q ≤ p) :
    State P (q::xs) (grow q slots) q := by
  obtain ⟨nd,sub,_,vs,ok⟩ := h
  refine ⟨List.nodup_cons.mpr ⟨newq,nd⟩, ?_, ?_, ?_, ?_⟩
  · simpa using (show ∀ x, x=q ∨ x ∈ xs → x ∈ P from
      fun x hx => hx.elim (fun e => e ▸ hq) (sub x))
  · intro p hp hn
    simp only [List.mem_cons, not_or] at hn
    exact lt_of_le_of_ne (least p hp hn.2) (Ne.symm hn.1)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hm
    · exact hq
    · exact vs _ (List.mem_filter.mp hm).1
  · intro p hp hn c hc hd
    obtain ⟨ne,old⟩ := not_or.mp (List.mem_cons.not.mp hn)
    rcases List.mem_cons.mp hc with rfl|mem
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply List.mem_filter.mpr
      refine ⟨ok p hp old c mem hd, ?_⟩
      apply bne_iff_ne.mpr
      intro hz
      exact ne (C.uniq p hp q hq c (sub c mem) hd (Nat.dvd_of_mod_eq_zero hz))

def subproducts (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: rest =>
    let ds := subproducts N rest
    ds ++ (ds.map (fun d => c*d)).filter (fun d => decide (d ≤ N))
theorem mem_subproducts (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subproducts N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subproducts
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subproducts N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subproducts N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)


def shifts (s limit : ℕ) (slots : List ℕ) : List ℕ :=
  (subproducts limit slots).flatMap fun d =>
    ([1,big] : List ℕ).flatMap fun t =>
      ([1,s,s*s,s*s*s] : List ℕ).flatMap fun b =>
        let w := t*b*d
        if w=0 ∨ limit<w then [] else
          (List.range ((limit/w).log2+1)).map (fun i => 2^i*w-1)

theorem shift_mem {s P xs slots last q limit} (C : Data s P) (h : State P xs slots last)
    (hq : q ∈ P) (hn : q ∉ xs) (least : ∀ p ∈ P, p ∉ xs → q ≤ p)
    (hl : q+1 ≤ limit) (cut : limit < 2^50) : q ∈ shifts s limit slots := by
  obtain ⟨_,_,_,hs,hop⟩ := h
  have s1 : s ≠ 1 := by rcases C.small with e|e <;> omega
  obtain ⟨i,u,hu,ei⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
  have u0 : u≠0 := by intro e; simp [e] at ei
  obtain ⟨j,v,hv,ej⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 s s1
  have v0 : v≠0 := by intro e; simp [e] at ej; contradiction
  obtain ⟨k,d,hd,ek⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=v) v0 big (by decide)
  have d0 : 0<d := Nat.pos_of_ne_zero (fun h => v0 (by simpa [h] using ek))
  have de : d ∣ q+1 := ⟨2^i*s^j*big^k,by rw [ei,ej,ek]; ring⟩
  have du : d ∣ u := ⟨s^j*big^k,by rw [ej,ek];ring⟩
  have dv : d ∣ v := ⟨big^k,by simpa [mul_comm] using ek⟩
  have mem {c : ℕ} (hc : c.Prime) (cd : c ∣ d) : c ∈ P := by
    have ne2 : c ≠ 2 := fun e => hu (e ▸ cd.trans du)
    rcases C.closure q hq c hc ne2 (cd.trans de) with h|e|e
    · exact h
    · exact False.elim (hv (e ▸ cd.trans dv))
    · exact False.elim (hd (e ▸ cd))
  have dd : d ∣ slots.prod := dvd_of_primes
    (fun c hc hdv => C.sq q hq c (mem hc ((dvd_mul_right c c).trans hdv))
      (by simpa [pow_two] using hdv.trans de))
    (fun c hc cd => by
      have cp := mem hc cd
      have c2 := (C.spec c cp).2
      have qq := C.spec q hq
      have le := two_mul_le hc c2 qq.1 qq.2 (cd.trans de)
      have cx : c ∈ xs := by by_contra no; have := least c cp no; have := hc.two_le; omega
      exact List.dvd_prod (hop q hq hn c cx (cd.trans de)))
  have ds := mem_subproducts limit slots (fun c hc => (C.spec _ (hs _ hc)).1) d dd
    ((Nat.le_of_dvd (by omega) de).trans hl)
  have form : q+1 = 2^i * (big^k*s^j*d) := by rw [ei,ej,ek];ring
  have spos : 0 < s := by rcases C.small with e|e <;> omega
  have bpos : 0<big := by decide
  have wp : 0 < big^k*s^j*d := by positivity
  have wle : big^k*s^j*d ≤ limit := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^i)).trans (form ▸ hl)
  have jle : j < 4 := by
    by_contra! hj
    have h1 := Nat.pow_le_pow_right spos hj
    have h2 : s^j ≤ big^k*s^j*d := (Nat.le_mul_of_pos_left _ (pow_pos bpos k)).trans (Nat.le_mul_of_pos_right _ d0)
    rcases C.small with e|e <;> subst s <;> norm_num at h1 cut <;> omega
  have kle : k < 2 := by
    by_contra! hk
    have h1 := Nat.pow_le_pow_right bpos hk
    have h2 : big^k ≤ big^k*s^j*d := (Nat.le_mul_of_pos_right _ (pow_pos spos j)).trans (Nat.le_mul_of_pos_right _ d0)
    change 67280421310721^2 ≤ big^k at h1
    norm_num only [Nat.reducePow] at h1 cut
    omega
  have il : i ≤ (limit/(big^k*s^j*d)).log2 :=
    (Nat.le_log2 (Nat.div_pos wle wp).ne').mpr ((Nat.le_div_iff_mul_le wp).mpr (form ▸ hl))
  refine List.mem_flatMap.mpr ⟨d,ds,List.mem_flatMap.mpr ⟨big^k,?_,List.mem_flatMap.mpr ⟨s^j,?_,?_⟩⟩⟩
  · interval_cases k <;> simp
  · interval_cases j <;> simp [pow_succ]
  · simp only [if_neg (not_or.mpr ⟨wp.ne',not_lt.mpr wle⟩)]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by omega⟩
end Gap
namespace Gap
open Finset
def gain (xs : List ℕ) := (xs.map (fun x => x+1)).prod

theorem gain_eq {xs : List ℕ} (nd : xs.Nodup) (pos : ∀ p ∈ xs, 0<p) :
    ∏ p ∈ xs.toFinset,(1+1/(p:ℚ)) = (gain xs:ℚ)/xs.prod := by
  rw [List.prod_toFinset _ nd]
  induction xs with
  | nil => simp [gain]
  | cons a l ih =>
    have ap := pos a List.mem_cons_self
    have an : (a:ℚ)≠0 := by positivity
    have eq := ih (List.nodup_cons.mp nd).2 (fun p hp => pos p (List.mem_cons_of_mem a hp))
    simp only [List.map_cons,List.prod_cons] at eq ⊢
    rw [eq]
    change (1+1/(a:ℚ))*((gain l:ℚ)/l.prod) = (((a+1)*gain l:ℕ):ℚ)/((a*l.prod:ℕ):ℚ)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [show 1+1/(a:ℚ)=((a:ℚ)+1)/a by field_simp, div_mul_div_comm]

theorem mass_le {s X : ℕ} (sm : s=274177 ∨ s=137089) (hX : 2 ≤ X) (C : Finset ℕ) :
    tailMass {s,big} {1,s,s*s,big} C.card X ≤ ((2*C.card+32 : ℕ):ℚ)/X+1/10^14 := by
  have xp : (0:ℚ)<X := by exact_mod_cast (show 0<X by omega)
  rcases sm with rfl|rfl <;>
    norm_num [tailMass,big,Finset.prod_insert,Finset.sum_insert] <;>
    field_simp <;> nlinarith

theorem cut {s P xs slots last} (C : Data s P) (st : State P xs slots last) {N : ℕ}
    (bound : 2 ≤ N)
    (num : (gain xs)*(10^14+1)*N + 2*xs.prod*((2*xs.length+32)*10^14+N) < 2*xs.prod*10^14*N)
    (no : ∀ p ∈ P, p ≤ N → p ∈ xs) : False := by
  classical
  let D : Finset ℕ := {1,s,s*s,big}
  let S : Finset ℕ := {s,big}
  have sp : s.Prime := by rcases C.small with e|e <;> rw [e] <;> norm_num
  have bp : big.Prime := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2.TenthArithmetic.prime_67280421310721
  have sP : ∀ p ∈ S, p.Prime := by simp [S,sp,bp]
  have dP : ∀ u ∈ D, Supported S u := by
    intro u hu
    simp only [D,mem_insert,mem_singleton] at hu
    refine ⟨?_,?_⟩
    · rcases hu with rfl|rfl|rfl|rfl <;> first | exact one_ne_zero | exact sp.ne_zero | exact mul_ne_zero sp.ne_zero sp.ne_zero | exact bp.ne_zero
    · intro r pr hd
      rcases hu with rfl|rfl|rfl|rfl
      · exact False.elim (pr.not_dvd_one hd)
      · simp [S,(Nat.prime_dvd_prime_iff_eq pr sp).mp hd]
      · have hd' := (pr.dvd_mul.mp hd).elim id id
        simp [S,(Nat.prime_dvd_prime_iff_eq pr sp).mp hd']
      · simp [S,(Nat.prime_dvd_prime_iff_eq pr bp).mp hd]
  have pos (p) (hp : p ∈ xs) := (C.spec p (st.2.1 _ hp)).1.pos
  have xp : 0<xs.prod := List.prod_pos pos
  have m := mass_le C.small bound xs.toFinset
  rw [List.toFinset_card_of_nodup st.1] at m
  have Np : (0:ℚ)<N := by exact_mod_cast (show 0<N by omega)
  have xq : (0:ℚ)<xs.prod := by exact_mod_cast xp
  have nQ : (gain xs:ℚ)*(10^14+1)*N + 2*(xs.prod:ℚ)*((2*(xs.length:ℚ)+32)*10^14+N) < 2*(xs.prod:ℚ)*10^14*N := by exact_mod_cast num
  have small : (1+1/(10:ℚ)^14)*((gain xs:ℚ)/xs.prod) <
      2 * (1-tailMass S D xs.toFinset.card N) := by
    have ar : (1+1/(10:ℚ)^14)*((gain xs:ℚ)/xs.prod) <
        2*(1-(((2*xs.length+32:ℕ):ℚ)/N+1/10^14)) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      generalize (xs.prod:ℚ)=b at nQ xq ⊢
      field_simp
      linarith
    rw [List.toFinset_card_of_nodup st.1]
    exact ar.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left m _) (by norm_num))
  have gp : (0:ℚ) ≤ gain xs := Nat.cast_nonneg _
  have ml : tailMass S D xs.toFinset.card N < 1 := by
    nlinarith [div_nonneg gp xq.le]
  have cl : ∀ c : ℕ, c.Prime → c≠2 → c∉S → ∀ p ∈ P, c∣p+1 → c∈P := by
    intro c pr h2 out p hp hd
    exact (C.closure p hp c pr h2 hd).resolve_right (by simpa [S] using out)
  have hi := high_product bound sP dP C.spec cl
    (fun c pr h2 out p hp q hq dp dq => C.uniq p hp q hq c (cl c pr h2 out p hp dp) dp dq)
    (fun p hp le => List.mem_toFinset.mpr (no p hp le)) ml
  let f := fun p : ℕ => (1+1/(p:ℚ))
  have dec := prod_filter_mul_prod_filter_not P (fun p => N<p) f
  have sub : P.filter (fun p => ¬N<p) ⊆ xs.toFinset :=
    fun p hp => List.mem_toFinset.mpr (no p (mem_filter.mp hp).1 (le_of_not_gt (mem_filter.mp hp).2))
  have lo : (∏ p ∈ P.filter (fun p => ¬N<p), f p) ≤ (gain xs:ℚ)/xs.prod := by
    rw [←gain_eq st.1 pos]
    exact prod_le_prod_of_subset_of_one_le sub (fun p _ => by positivity) (fun p _ _ => by simp [f])
  have tot : (∏ p ∈ P, f p) ≤ (1/(1-tailMass S D xs.toFinset.card N))*((gain xs:ℚ)/xs.prod) := by
    rw [←dec]
    exact mul_le_mul hi lo (prod_nonneg (fun p _ => by dsimp [f];positivity)) (by positivity)
  have corr : (1+1/(2:ℚ)^64)*(1+1/(s:ℚ)^4)*(1+1/(big:ℚ)^4) ≤ 1+1/(10:ℚ)^14 := by
    rcases C.small with e|e <;> rw [e] <;> norm_num [big]
  have contra := C.above.trans (mul_le_mul corr tot (prod_nonneg (fun p _ => by positivity)) (by norm_num))
  have mh : 0 < 1-tailMass S D xs.toFinset.card N := sub_pos.mpr ml
  have fin : (1+1/(10:ℚ)^14)*(1/(1-tailMass S D xs.toFinset.card N)*((gain xs:ℚ)/xs.prod)) < 2 := by
    rw [show (1+1/(10:ℚ)^14)*(1/(1-tailMass S D xs.toFinset.card N)*((gain xs:ℚ)/xs.prod)) =
        ((1+1/(10:ℚ)^14)*((gain xs:ℚ)/xs.prod))/(1-tailMass S D xs.toFinset.card N) by ring]
    exact (div_lt_iff₀ mh).mpr small
  exact (not_lt_of_ge contra) fin
end Gap
namespace Gap
-- Trial divisors grouped by residue modulo 257. Each rejection checks actual divisibility.
def factors (r : ℕ) : List ℕ :=
(if r ≤ 128 then (if r ≤ 64 then (if r ≤ 32 then (if r ≤ 16 then (if r ≤ 8 then (if r ≤ 4 then (if r ≤ 2 then (if r ≤ 1 then (if r ≤ 0 then [3, 7, 79, 103] else [3, 5, 7, 11, 17, 61, 197]) else [3, 5, 11]) else (if r ≤ 3 then [3, 5, 31] else [3, 5, 11, 29, 7873])) else (if r ≤ 6 then (if r ≤ 5 then [3, 5, 7, 11] else [3, 1531]) else (if r ≤ 7 then [3, 5, 7, 13, 17, 19, 31] else [5, 41, 43, 6067]))) else (if r ≤ 12 then (if r ≤ 10 then (if r ≤ 9 then [3, 5] else [3, 7]) else (if r ≤ 11 then [3, 11, 19] else [3, 5, 7, 13, 23])) else (if r ≤ 14 then (if r ≤ 13 then [3, 5, 7, 11, 31, 89, 283, 523, 20897] else [3, 7, 13, 439, 599, 33773]) else (if r ≤ 15 then [3, 5, 7, 17, 317] else [3, 5, 7, 13, 17, 67, 21407])))) else (if r ≤ 24 then (if r ≤ 20 then (if r ≤ 18 then (if r ≤ 17 then [3] else [3, 5, 13, 37]) else (if r ≤ 19 then [3, 5, 17, 5051] else [3, 5, 7])) else (if r ≤ 22 then (if r ≤ 21 then [3, 5, 7] else [3, 5, 7, 11]) else (if r ≤ 23 then [3, 7, 1051] else [3, 5, 7, 11, 13, 41, 2473, 28627]))) else (if r ≤ 28 then (if r ≤ 26 then (if r ≤ 25 then [3, 5, 7, 137] else [3, 5]) else (if r ≤ 27 then [3, 5, 11] else [3, 5, 11, 19, 109, 2297])) else (if r ≤ 30 then (if r ≤ 29 then [3, 5, 13, 47, 191, 5477] else [3]) else (if r ≤ 31 then [3, 5, 7, 11, 223] else [3, 5, 19, 59]))))) else (if r ≤ 48 then (if r ≤ 40 then (if r ≤ 36 then (if r ≤ 34 then (if r ≤ 33 then [3, 5, 13, 37, 47, 233] else [3, 5]) else (if r ≤ 35 then [7, 3049] else [3, 5, 7])) else (if r ≤ 38 then (if r ≤ 37 then [3, 13, 43, 61] else [3, 5, 7]) else (if r ≤ 39 then [3] else [3, 5, 7, 11, 248117]))) else (if r ≤ 44 then (if r ≤ 42 then (if r ≤ 41 then [3, 5, 7, 29, 41, 397, 90107] else [3, 11]) else (if r ≤ 43 then [3, 29] else [3, 37])) else (if r ≤ 46 then (if r ≤ 45 then [3, 5, 173] else [3, 5]) else (if r ≤ 47 then [3, 5, 31] else [3, 5, 29, 383])))) else (if r ≤ 56 then (if r ≤ 52 then (if r ≤ 50 then (if r ≤ 49 then [3, 5, 7, 13, 479] else [3, 7, 47]) else (if r ≤ 51 then [3, 5, 1447, 2239] else [3, 5, 13, 23])) else (if r ≤ 54 then (if r ≤ 53 then [3, 7, 1811] else [3, 5, 7, 23, 31, 113]) else (if r ≤ 55 then [3, 5, 7, 71] else [3, 5, 17]))) else (if r ≤ 60 then (if r ≤ 58 then (if r ≤ 57 then [3, 7, 13, 41] else [3, 5, 7, 13]) else (if r ≤ 59 then [3, 5, 7, 13] else [3])) else (if r ≤ 62 then (if r ≤ 61 then [3, 5, 7, 11, 19, 6917] else [3, 5, 67, 79]) else (if r ≤ 63 then [3, 5] else [3, 9473, 19379])))))) else (if r ≤ 96 then (if r ≤ 80 then (if r ≤ 72 then (if r ≤ 68 then (if r ≤ 66 then (if r ≤ 65 then [3, 7, 23] else [3, 79]) else (if r ≤ 67 then [3, 5, 13] else [3, 5, 11, 17])) else (if r ≤ 70 then (if r ≤ 69 then [3, 5, 7, 3623] else [3, 5, 11]) else (if r ≤ 71 then [3, 19] else [3, 7, 19]))) else (if r ≤ 76 then (if r ≤ 74 then (if r ≤ 73 then [3, 7, 11, 31] else [3]) else (if r ≤ 75 then [3, 5, 113, 5821, 55381] else [3, 5, 13])) else (if r ≤ 78 then (if r ≤ 77 then [3, 5, 7, 895861] else [3, 5, 4903, 1299007]) else (if r ≤ 79 then [3, 5, 7, 13, 9439] else [3])))) else (if r ≤ 88 then (if r ≤ 84 then (if r ≤ 82 then (if r ≤ 81 then [3, 5, 11, 13] else [3, 150889]) else (if r ≤ 83 then [3, 5, 7, 5023, 14939] else [3, 11, 101, 151])) else (if r ≤ 86 then (if r ≤ 85 then [3, 7, 13] else [3, 5, 7, 47]) else (if r ≤ 87 then [3, 11, 1381] else [3, 37, 43, 29009]))) else (if r ≤ 92 then (if r ≤ 90 then (if r ≤ 89 then [3, 61] else [3, 13, 29]) else (if r ≤ 91 then [3, 5, 13, 41, 107] else [3, 7, 13, 53, 97, 719])) else (if r ≤ 94 then (if r ≤ 93 then [3, 13, 107] else [3, 7]) else (if r ≤ 95 then [3, 5, 2129, 18583] else [3, 5]))))) else (if r ≤ 112 then (if r ≤ 104 then (if r ≤ 100 then (if r ≤ 98 then (if r ≤ 97 then [3, 5, 281] else [3, 5, 73, 491, 443867]) else (if r ≤ 99 then [3, 5, 7, 19, 137] else [3, 7, 11, 19, 2693])) else (if r ≤ 102 then (if r ≤ 101 then [3, 7, 17] else [3, 5]) else (if r ≤ 103 then [3, 5, 7, 13] else [3, 19, 53, 167, 461]))) else (if r ≤ 108 then (if r ≤ 106 then (if r ≤ 105 then [3, 5, 17] else [3, 5]) else (if r ≤ 107 then [3, 5, 11, 13, 29] else [3, 11, 103, 311])) else (if r ≤ 110 then (if r ≤ 109 then [3, 5, 7] else [3, 5, 7, 29, 6791]) else (if r ≤ 111 then [3, 7] else [5, 7, 17, 31013])))) else (if r ≤ 120 then (if r ≤ 116 then (if r ≤ 114 then (if r ≤ 113 then [3, 5, 7, 13] else [3, 5, 7, 1153]) else (if r ≤ 115 then [3, 5, 7] else [3, 5])) else (if r ≤ 118 then (if r ≤ 117 then [3, 17, 19] else [3, 11, 17, 73]) else (if r ≤ 119 then [3, 5, 11, 19] else [3, 5, 79, 39113]))) else (if r ≤ 124 then (if r ≤ 122 then (if r ≤ 121 then [3, 5, 13, 29] else [3, 181, 7247]) else (if r ≤ 123 then [3, 5, 203821] else [3, 5, 37])) else (if r ≤ 126 then (if r ≤ 125 then [3] else [7]) else (if r ≤ 127 then [3, 5, 7, 11, 17, 47, 71, 373] else [3, 5, 7, 13, 17, 26597]))))))) else (if r ≤ 192 then (if r ≤ 160 then (if r ≤ 144 then (if r ≤ 136 then (if r ≤ 132 then (if r ≤ 130 then (if r ≤ 129 then [3, 11, 47, 761, 76243] else [3, 37]) else (if r ≤ 131 then [3, 5, 7, 37, 211] else [3])) else (if r ≤ 134 then (if r ≤ 133 then [3, 7, 11, 18719] else [3, 5, 7, 11]) else (if r ≤ 135 then [3, 5, 19, 59, 163, 701, 10529] else [3, 5, 7, 47, 211, 5209, 80909, 109073]))) else (if r ≤ 140 then (if r ≤ 138 then (if r ≤ 137 then [3, 5, 7, 101, 163] else [3, 7, 17]) else (if r ≤ 139 then [3, 5, 13, 67] else [3, 5])) else (if r ≤ 142 then (if r ≤ 141 then [3, 5, 11] else [3, 5, 7, 761, 8297]) else (if r ≤ 143 then [3, 5, 11, 17] else [3, 5, 11, 13])))) else (if r ≤ 152 then (if r ≤ 148 then (if r ≤ 146 then (if r ≤ 145 then [3, 5] else [3, 5, 7, 13, 19, 587]) else (if r ≤ 147 then [3, 13, 37, 103, 229153] else [3, 5])) else (if r ≤ 150 then (if r ≤ 149 then [3, 5, 11, 107] else [3, 5]) else (if r ≤ 151 then [3, 19, 113] else [3, 5]))) else (if r ≤ 156 then (if r ≤ 154 then (if r ≤ 153 then [3, 5, 37, 211] else [3, 17]) else (if r ≤ 155 then [3, 13, 19, 27823] else [3, 5, 71, 199, 11083])) else (if r ≤ 158 then (if r ≤ 157 then [3, 5, 19, 29, 1483, 1511] else [3, 5, 7]) else (if r ≤ 159 then [3, 5] else [3, 5, 7, 13]))))) else (if r ≤ 176 then (if r ≤ 168 then (if r ≤ 164 then (if r ≤ 162 then (if r ≤ 161 then [5, 19, 233] else [3, 7, 11, 317]) else (if r ≤ 163 then [3, 7, 13] else [3, 5, 11, 4481])) else (if r ≤ 166 then (if r ≤ 165 then [3, 7, 109] else [3, 673, 6131]) else (if r ≤ 167 then [3, 5, 13, 271, 1423, 1447] else [7, 19]))) else (if r ≤ 172 then (if r ≤ 170 then (if r ≤ 169 then [3, 5] else [3, 29]) else (if r ≤ 171 then [3, 29, 31] else [3, 5, 13, 61])) else (if r ≤ 174 then (if r ≤ 173 then [3, 13, 41] else [3, 5, 19, 47]) else (if r ≤ 175 then [3, 5, 13] else [3, 5, 79, 83])))) else (if r ≤ 184 then (if r ≤ 180 then (if r ≤ 178 then (if r ≤ 177 then [3, 5, 3347, 5783] else [3, 5, 7, 883]) else (if r ≤ 179 then [3, 5, 19] else [3, 5, 1511, 4021, 83047])) else (if r ≤ 182 then (if r ≤ 181 then [3, 7, 617, 3121] else [3, 7, 11, 23, 101]) else (if r ≤ 183 then [3, 5, 137] else [3, 5]))) else (if r ≤ 188 then (if r ≤ 186 then (if r ≤ 185 then [3, 5, 11, 13, 19, 23] else [3, 5, 89, 811]) else (if r ≤ 187 then [3, 5, 7, 11, 29, 307] else [3, 5, 7, 11])) else (if r ≤ 190 then (if r ≤ 189 then [3, 54907] else [3, 5, 19]) else (if r ≤ 191 then [3] else [3, 5, 13])))))) else (if r ≤ 224 then (if r ≤ 208 then (if r ≤ 200 then (if r ≤ 196 then (if r ≤ 194 then (if r ≤ 193 then [3, 5, 7, 47] else [17, 19, 31, 59]) else (if r ≤ 195 then [3, 5, 127, 3697] else [3, 5, 7, 19, 2437])) else (if r ≤ 198 then (if r ≤ 197 then [3, 5, 7, 17, 23, 281] else [3, 5, 11, 23, 131, 151, 13309]) else (if r ≤ 199 then [3, 5, 227] else [3, 5, 7, 31]))) else (if r ≤ 204 then (if r ≤ 202 then (if r ≤ 201 then [3, 11, 13, 440717] else [3, 7, 11, 569]) else (if r ≤ 203 then [3, 5, 7, 113] else [3, 5, 7])) else (if r ≤ 206 then (if r ≤ 205 then [3, 7] else [3, 19, 29, 31]) else (if r ≤ 207 then [3, 5] else [3, 5])))) else (if r ≤ 216 then (if r ≤ 212 then (if r ≤ 210 then (if r ≤ 209 then [3, 5, 13] else [3, 5, 7]) else (if r ≤ 211 then [3, 7, 11, 13, 89, 83903] else [3, 5])) else (if r ≤ 214 then (if r ≤ 213 then [3, 5, 17] else [3, 5, 7, 43]) else (if r ≤ 215 then [3, 5, 13, 23, 47] else [3]))) else (if r ≤ 220 then (if r ≤ 218 then (if r ≤ 217 then [3, 5, 7, 13] else [3, 5, 7, 71]) else (if r ≤ 219 then [3, 5, 13, 3529] else [3, 5, 7, 73, 229, 463, 673, 20333])) else (if r ≤ 222 then (if r ≤ 221 then [3, 5, 11] else [3, 5, 11, 661]) else (if r ≤ 223 then [3, 5, 7, 26627, 55117] else [3, 5, 7, 233, 3041, 8941]))))) else (if r ≤ 240 then (if r ≤ 232 then (if r ≤ 228 then (if r ≤ 226 then (if r ≤ 225 then [3] else [3, 5, 13, 113]) else (if r ≤ 227 then [3, 7, 59, 919, 11299, 169667] else [3, 5, 7, 13])) else (if r ≤ 230 then (if r ≤ 229 then [3, 5, 7, 13] else [3, 5, 28201]) else (if r ≤ 231 then [3, 5, 5197] else [3]))) else (if r ≤ 236 then (if r ≤ 234 then (if r ≤ 233 then [3, 5, 7, 43, 49459] else [3, 7, 11]) else (if r ≤ 235 then [3, 5, 41, 197] else [3, 17, 19])) else (if r ≤ 238 then (if r ≤ 237 then [3, 5, 37, 79, 1753] else [3, 29, 31]) else (if r ≤ 239 then [3, 5, 7, 17, 67] else [3, 7, 17, 37, 43])))) else (if r ≤ 248 then (if r ≤ 244 then (if r ≤ 242 then (if r ≤ 241 then [3, 5, 11, 13, 19, 41] else [3, 5, 7, 353]) else (if r ≤ 243 then [3, 5] else [3, 5, 31, 53])) else (if r ≤ 246 then (if r ≤ 245 then [3, 23] else [3, 5]) else (if r ≤ 247 then [3, 5, 7, 719] else [3, 7, 11, 19, 23, 59, 431, 1033]))) else (if r ≤ 252 then (if r ≤ 250 then (if r ≤ 249 then [3, 5, 7, 37, 307, 33601] else [3, 5, 31]) else (if r ≤ 251 then [3, 5] else [3, 5, 37, 991])) else (if r ≤ 254 then (if r ≤ 253 then [3, 5, 19, 23] else [3, 5, 7, 31, 13367]) else (if r ≤ 255 then [3, 7, 11, 9241] else []))))))))
end Gap
namespace Gap
open Finset

def cutoff (len a b : ℕ) : ℕ :=
  2*b*((2*len+32)*10^14) / (2*b*10^14 - (10^14+1)*a - 2*b) + 1

def valid (len a b N : ℕ) : Bool :=
  Nat.ble 2 N && Nat.blt (N+1) (2^50) &&
    Nat.blt (a*(10^14+1)*N + 2*b*((2*len+32)*10^14+N)) (2*b*10^14*N)

def composite (q : ℕ) := (factors (q%257)).any (fun d => Nat.blt 1 d && Nat.blt d q && q%d == 0)

def eligible (xs : List ℕ) (a b last q : ℕ) : Bool :=
  Nat.blt last q && Nat.blt (a*(q+1)) (2*b*q) && q%2 == 1 && !xs.contains q && !composite q

theorem below_prefix {s P xs slots last} (C : Data s P) (st : State P xs slots last) :
    gain xs < 2*xs.prod := by
  have pos := fun p hp => (C.spec p (st.2.1 p hp)).1.pos
  have gp := gain_eq st.1 pos
  have sub : xs.toFinset ⊆ P := fun p hp => st.2.1 p (List.mem_toFinset.mp hp)
  have bd := prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => by positivity) (fun p _ _ => by simp)
  rw [gp] at bd
  have v := (div_lt_iff₀ (by exact_mod_cast List.prod_pos pos : (0:ℚ)<xs.prod)).mp (bd.trans_lt C.below)
  exact_mod_cast v

theorem branch {s P xs slots last N} (C : Data s P) (st : State P xs slots last)
    (ok : valid xs.length (gain xs) xs.prod N = true) :
    ∃ q ∈ (shifts s (N+1) slots).filter (eligible xs (gain xs) xs.prod last),
      last < q ∧ q ≤ N ∧ State P (q::xs) (grow q slots) q := by
  simp only [valid,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ok
  have ex : ∃ p, p ∈ P ∧ p ≤ N ∧ p ∉ xs := by
    by_contra! no
    exact cut C st ok.1.1 ok.2 no
  let q := Nat.find ex
  obtain ⟨hq,lo,hn⟩ := Nat.find_spec ex
  have least (p) (hp : p ∈ P) (newp : p ∉ xs) : q ≤ p := by
    by_cases le : p≤N
    · exact Nat.find_min' ex ⟨hp,le,newp⟩
    · change Nat.find ex ≤ p; omega
  have advanced := advance C st hq hn least
  have lt := st.2.2.1 q hq hn
  have pr := (C.spec q hq).1
  have ncomp : composite q = false := by
    rw [composite,List.any_eq_false]
    intro d hd he
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at he
    rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero he.2) with e|e <;> omega
  refine ⟨q,List.mem_filter.mpr ⟨shift_mem C st hq hn least (by omega) ok.1.2,?_⟩,lt,lo,advanced⟩
  have bd := below_prefix C advanced
  change (q+1)*gain xs < 2*(q*xs.prod) at bd
  have odd := pr.eq_two_or_odd.resolve_left (C.spec q hq).2
  simp only [eligible,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,Bool.not_eq_true',ncomp]
  exact ⟨⟨⟨⟨lt, by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bd⟩,odd⟩,by simpa using hn⟩,True.intro⟩

def search (s : ℕ) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, xs, slots,last =>
    let a := gain xs
    let b := xs.prod
    let N := cutoff xs.length a b
    valid xs.length a b N &&
      (Nat.ble N last || ((shifts s (N+1) slots).filter (eligible xs a b last)).all
        (fun q => search s f (q::xs) (grow q slots) q))

theorem sound {s P} (C : Data s P) : ∀ f xs slots last, search s f xs slots last = true →
    State P xs slots last → False := by
  intro f
  induction f with
  | zero => simp [search]
  | succ f ih =>
    intro xs slots last h st
    rw [search,Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨q,hm,lt,lo,adv⟩ := branch C st h.1
    rcases h.2 with le | all
    · rw [Nat.ble_eq] at le
      omega
    · exact ih _ _ _ (List.all_eq_true.mp all q hm) adv
end Gap
namespace Gap
open Finset

def seed (s : ℕ) : List ℕ :=
  if s=137089 then [3,5,7,19,31,223,274177] else [3,5,7,19,31,223]

theorem root_state {s P} (C : Data s P) (hs : ∀ p ∈ seed s, p ∈ P) :
    State P (seed s) [19,31,223] 1 := by
  have five : 5 ∈ seed s := by rcases C.small with e|e <;> rw [e] <;> decide
  have nin : 19 ∈ seed s := by rcases C.small with e|e <;> rw [e] <;> decide
  have two : 223 ∈ seed s := by rcases C.small with e|e <;> rw [e] <;> decide
  refine ⟨?_,hs,fun p hp _ => (C.spec p hp).1.one_lt,?_,?_⟩
  · rcases C.small with e|e <;> rw [e] <;> decide
  · intro c hc
    apply hs
    rcases C.small with e|e <;> rw [e] <;> simp [seed] at hc ⊢ <;> tauto
  · intro p hp newp c hc hd
    have kill (z : ℕ) (hz : z ∈ seed s) (dvd : c ∣ z+1) : False :=
      newp ((C.uniq p hp z (hs z hz) c (hs c hc) hd dvd) ▸ hz)
    have cases : c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=31 ∨ c=223 ∨ c=274177 := by
      rcases C.small with e|e <;> rw [e] at hc <;> simp [seed] at hc <;> tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (kill 5 five (by decide)).elim
    · exact (kill 19 nin (by decide)).elim
    · exact (kill 223 two (by decide)).elim
    · decide
    · decide
    · decide
    · exact (C.block p hp (hs _ hc) hd).elim

end Gap
namespace Gap
open Finset

theorem finish
    (first : ∀ {P}, Data 274177 P → State P (seed 274177) [19,31,223] 1 → False)
    (second : ∀ {P}, Data 137089 P → State P (seed 137089) [19,31,223] 1 → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2.H1 := by
  intro S P pair spec fixed anc block cl sq uniq below
  by_contra! above
  obtain ⟨s,sm,rfl⟩ : ∃ s : ℕ, (s=274177 ∨ s=137089) ∧ S={s,big} := by
    rcases pair with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  have neq : s ≠ big := by rcases sm with e|e <;> rw [e] <;> decide
  have C : Data s P :=
    { small := sm
      spec := fun p hp => ⟨(spec _ hp).1,(spec _ hp).2.1⟩
      closure := fun p hp c pr ne dv => by simpa only [mem_insert,mem_singleton] using cl p hp c pr ne dv
      sq := sq
      uniq := uniq
      block := block
      below := below
      above := by simpa [Finset.prod_insert,neq,mul_assoc] using above }
  have mem : ∀ x ∈ seed s, x ∈ P := by
    intro x hx
    rcases sm with e|e
    · rw [e] at hx
      apply fixed
      simpa [seed] using hx
    · rw [e] at hx anc
      have hp : 274177 ∈ P := anc.resolve_right (by decide)
      change x ∈ ([3,5,7,19,31,223,274177] : List ℕ) at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hp | exact fixed (by decide)
  have st := root_state C mem
  rcases sm with rfl|rfl
  · exact first C st
  · exact second C st
end Gap
namespace Gap

def chunk (s f : ℕ) (xs slots : List ℕ) (last : ℕ) (delegated : List ℕ) :=
  let a := gain xs
  let b := xs.prod
  let N := cutoff xs.length a b
  valid xs.length a b N &&
    (Nat.ble N last || ((shifts s (N+1) slots).filter (eligible xs a b last)).all
      (fun q => delegated.contains q || search s f (q::xs) (grow q slots) q))

theorem chunk_sound {s P} (C : Data s P) {xs slots last} (f : ℕ) (delegated : List ℕ)
    (ok : chunk s f xs slots last delegated = true)
    (done : ∀ q ∈ delegated, State P (q::xs) (grow q slots) q → False) :
    State P xs slots last → False := by
  intro st
  simp only [chunk,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨q,hm,lt,lo,adv⟩ := branch C st ok.1
  rcases ok.2 with h|h
  · rw [Nat.ble_eq] at h
    omega
  · have hh := List.all_eq_true.mp h _ hm
    rw [Bool.or_eq_true] at hh
    rcases hh with h|h
    · exact done q (by simpa using h) adv
    · exact sound C f _ _ _ h adv
end Gap
namespace Gap
private theorem n0 {P} (C : Data 274177 P) : State P [155383,131071,19423,7933,3967,607,3,5,7,19,31,223] [155383,131071,7933,223] 155383 → False := by
  exact sound C 7 _ _ _ (by decide +kernel)

private theorem n1 {P} (C : Data 274177 P) : State P [131071,19423,7933,3967,607,3,5,7,19,31,223] [131071,19423,7933,223] 131071 → False := by
  apply chunk_sound C 8 [155383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n0 C

private theorem n2 {P} (C : Data 274177 P) : State P [19423,7933,3967,607,3,5,7,19,31,223] [19423,7933,223] 19423 → False := by
  apply chunk_sound C 9 [131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n1 C

private theorem n3 {P} (C : Data 274177 P) : State P [7933,3967,607,3,5,7,19,31,223] [7933,607,223] 7933 → False := by
  apply chunk_sound C 10 [19423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n2 C

private theorem n4 {P} (C : Data 274177 P) : State P [524287,131071,16381,8191,3967,607,3,5,7,19,31,223] [524287,131071,16381,3967,607,223] 524287 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n5 {P} (C : Data 274177 P) : State P [131071,16381,8191,3967,607,3,5,7,19,31,223] [131071,16381,3967,607,223] 131071 → False := by
  apply chunk_sound C 7 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n4 C

private theorem n6 {P} (C : Data 274177 P) : State P [16381,8191,3967,607,3,5,7,19,31,223] [16381,3967,607,223] 16381 → False := by
  apply chunk_sound C 8 [131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n5 C

private theorem n7 {P} (C : Data 274177 P) : State P [524287,19423,8191,3967,607,3,5,7,19,31,223] [524287,19423,8191,3967,223] 524287 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n8 {P} (C : Data 274177 P) : State P [262111,155383,19423,8191,3967,607,3,5,7,19,31,223] [262111,155383,3967,223] 262111 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n9 {P} (C : Data 274177 P) : State P [155383,19423,8191,3967,607,3,5,7,19,31,223] [155383,8191,3967,223] 155383 → False := by
  apply chunk_sound C 6 [262111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n8 C

private theorem n10 {P} (C : Data 274177 P) : State P [1048447,524287,131071,19423,8191,3967,607,3,5,7,19,31,223] [1048447,524287,131071,19423,3967,223] 1048447 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n11 {P} (C : Data 274177 P) : State P [524287,131071,19423,8191,3967,607,3,5,7,19,31,223] [524287,131071,19423,8191,3967,223] 524287 → False := by
  apply chunk_sound C 6 [1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n10 C

private theorem n12 {P} (C : Data 274177 P) : State P [524221,262111,131071,19423,8191,3967,607,3,5,7,19,31,223] [524221,131071,19423,3967,223] 524221 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n13 {P} (C : Data 274177 P) : State P [262111,131071,19423,8191,3967,607,3,5,7,19,31,223] [262111,131071,19423,3967,223] 262111 → False := by
  apply chunk_sound C 7 [524221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n12 C

private theorem n14 {P} (C : Data 274177 P) : State P [1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [1048573,1048447,155383,131071,3967,223] 1048573 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n15 {P} (C : Data 274177 P) : State P [1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [1048447,524287,155383,131071,3967,223] 1048447 → False := by
  apply chunk_sound C 5 [1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n14 C

private theorem n16 {P} (C : Data 274177 P) : State P [524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [524287,155383,131071,8191,3967,223] 524287 → False := by
  apply chunk_sound C 6 [1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n15 C

private theorem n17 {P} (C : Data 274177 P) : State P [524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [524287,262111,155383,131071,3967,223] 524287 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n18 {P} (C : Data 274177 P) : State P [1769281,524287,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [1769281,524287,524221,155383,131071] 1769281 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n19 {P} (C : Data 274177 P) : State P [1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [1769281,1048573,524221,155383,131071] 1769281 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n20 {P} (C : Data 274177 P) : State P [1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [1048573,524221,155383,131071,3967,223] 1048573 → False := by
  apply chunk_sound C 6 [1769281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n19 C

private theorem n21 {P} (C : Data 274177 P) : State P [524287,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [524287,524221,155383,131071,3967,223] 524287 → False := by
  apply chunk_sound C 7 [1769281,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n18 C
  · exact n20 C

private theorem n22 {P} (C : Data 274177 P) : State P [524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [524221,155383,131071,3967,223] 524221 → False := by
  apply chunk_sound C 8 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n21 C

private theorem n23 {P} (C : Data 274177 P) : State P [262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [262111,155383,131071,3967,223] 262111 → False := by
  apply chunk_sound C 9 [524287,524221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n17 C
  · exact n22 C

private theorem n24 {P} (C : Data 274177 P) : State P [155383,131071,19423,8191,3967,607,3,5,7,19,31,223] [155383,131071,8191,3967,223] 155383 → False := by
  apply chunk_sound C 10 [524287,262111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n16 C
  · exact n23 C

private theorem n25 {P} (C : Data 274177 P) : State P [131071,19423,8191,3967,607,3,5,7,19,31,223] [131071,19423,8191,3967,223] 131071 → False := by
  apply chunk_sound C 11 [524287,262111,155383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n11 C
  · exact n13 C
  · exact n24 C

private theorem n26 {P} (C : Data 274177 P) : State P [155383,126943,19423,8191,3967,607,3,5,7,19,31,223] [155383,126943,8191,223] 155383 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n27 {P} (C : Data 274177 P) : State P [524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [524287,131071,126943,19423,8191,223] 524287 → False := by
  exact sound C 8 _ _ _ (by decide +kernel)

private theorem n28 {P} (C : Data 274177 P) : State P [1048573,524287,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1048573,262111,131071,126943,19423,223] 1048573 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n29 {P} (C : Data 274177 P) : State P [524287,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [524287,262111,131071,126943,19423,223] 524287 → False := by
  apply chunk_sound C 7 [1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n28 C

private theorem n30 {P} (C : Data 274177 P) : State P [4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [4194271,524287,524221,126943,19423,223] 4194271 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n31 {P} (C : Data 274177 P) : State P [259979263,67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [259979263,67108351,1048573,524221,19423,223] 259979263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n32 {P} (C : Data 274177 P) : State P [67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [67108351,1048573,524221,126943,19423,223] 67108351 → False := by
  apply chunk_sound C 5 [259979263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n31 C

private theorem n33 {P} (C : Data 274177 P) : State P [489131767,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [489131767,16248703,1048573,524221,131071,19423] 489131767 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n34 {P} (C : Data 274177 P) : State P [116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [116916223,16248703,1048573,524221,131071,19423] 116916223 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n35 {P} (C : Data 274177 P) : State P [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [636452863,67108351,16248703,1048573,524221,223] 636452863 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n36 {P} (C : Data 274177 P) : State P [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [636452863,536866807,16248703,1048573,524221,223] 636452863 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n37 {P} (C : Data 274177 P) : State P [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [536866807,16248703,1048573,524221,19423,223] 536866807 → False := by
  apply chunk_sound C 5 [636452863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n36 C

private theorem n38 {P} (C : Data 274177 P) : State P [536866807,489131767,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [536866807,489131767,16248703,1048573,524221,19423] 536866807 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n39 {P} (C : Data 274177 P) : State P [489131767,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [489131767,67108351,16248703,1048573,524221,19423] 489131767 → False := by
  apply chunk_sound C 6 [536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n38 C

private theorem n40 {P} (C : Data 274177 P) : State P [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [536866807,116916223,16248703,1048573,524221,19423] 536866807 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n41 {P} (C : Data 274177 P) : State P [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [116916223,67108351,16248703,1048573,524221,19423] 116916223 → False := by
  apply chunk_sound C 6 [536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n40 C

private theorem n42 {P} (C : Data 274177 P) : State P [67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [67108351,16248703,1048573,524221,19423,223] 67108351 → False := by
  apply chunk_sound C 7 [636452863,536866807,489131767,116916223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n35 C
  · exact n37 C
  · exact n39 C
  · exact n41 C

private theorem n43 {P} (C : Data 274177 P) : State P [16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [16248703,1048573,524221,131071,19423,223] 16248703 → False := by
  apply chunk_sound C 8 [489131767,116916223,67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n33 C
  · exact n34 C
  · exact n42 C

private theorem n44 {P} (C : Data 274177 P) : State P [1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1048573,524221,131071,126943,19423,223] 1048573 → False := by
  apply chunk_sound C 9 [67108351,16248703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n32 C
  · exact n43 C

private theorem n45 {P} (C : Data 274177 P) : State P [524287,524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [524287,524221,131071,126943,19423,223] 524287 → False := by
  apply chunk_sound C 10 [4194271,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n30 C
  · exact n44 C

private theorem n46 {P} (C : Data 274177 P) : State P [524221,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [524221,131071,126943,19423,223] 524221 → False := by
  apply chunk_sound C 11 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n45 C

private theorem n47 {P} (C : Data 274177 P) : State P [262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [262111,131071,126943,19423,223] 262111 → False := by
  apply chunk_sound C 12 [524287,524221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n29 C
  · exact n46 C

private theorem n48 {P} (C : Data 274177 P) : State P [16248703,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [16248703,524287,155383,131071,8191,223] 16248703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n49 {P} (C : Data 274177 P) : State P [33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [33554167,524287,155383,126943,8191,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n50 {P} (C : Data 274177 P) : State P [1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,16248703,524287,155383,8191,223] 1073733343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n51 {P} (C : Data 274177 P) : State P [2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [2079833983,233803903,33554167,524287,155383] 2079833983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n52 {P} (C : Data 274177 P) : State P [233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [233803903,33554167,16248703,524287,155383] 233803903 → False := by
  apply chunk_sound C 5 [2079833983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n51 C

private theorem n53 {P} (C : Data 274177 P) : State P [2079833983,489131767,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [2079833983,489131767,33554167,524287,155383,8191] 2079833983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n54 {P} (C : Data 274177 P) : State P [2079833983,1073733343,489131767,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [2079833983,1073733343,489131767,524287,155383,8191] 2079833983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n55 {P} (C : Data 274177 P) : State P [1073733343,489131767,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,489131767,16248703,524287,155383,8191] 1073733343 → False := by
  apply chunk_sound C 5 [2079833983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n54 C

private theorem n56 {P} (C : Data 274177 P) : State P [489131767,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [489131767,33554167,16248703,524287,155383,8191] 489131767 → False := by
  apply chunk_sound C 6 [2079833983,1073733343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n53 C
  · exact n55 C

private theorem n57 {P} (C : Data 274177 P) : State P [33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [33554167,16248703,524287,155383,8191,223] 33554167 → False := by
  apply chunk_sound C 7 [1073733343,233803903,489131767] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n50 C
  · exact n52 C
  · exact n56 C

private theorem n58 {P} (C : Data 274177 P) : State P [16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [16248703,4194271,524287,155383,8191,223] 16248703 → False := by
  apply chunk_sound C 8 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n57 C

private theorem n59 {P} (C : Data 274177 P) : State P [233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [233803903,33554167,16777183,155383,126943] 233803903 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n60 {P} (C : Data 274177 P) : State P [1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,16777183,155383,126943,8191,223] 1073733343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n61 {P} (C : Data 274177 P) : State P [1073733343,489131767,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,489131767,16777183,155383,126943,8191] 1073733343 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n62 {P} (C : Data 274177 P) : State P [489131767,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [489131767,33554167,16777183,155383,126943,8191] 489131767 → False := by
  apply chunk_sound C 6 [1073733343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n61 C

private theorem n63 {P} (C : Data 274177 P) : State P [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,259979263,16777183,155383,8191,223] 1073733343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n64 {P} (C : Data 274177 P) : State P [2147483647,489131767,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [2147483647,489131767,259979263,33554167,16777183,155383,8191] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n65 {P} (C : Data 274177 P) : State P [1073733343,489131767,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [1073733343,489131767,259979263,16777183,155383,8191] 1073733343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n66 {P} (C : Data 274177 P) : State P [489131767,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [489131767,259979263,33554167,16777183,155383,8191] 489131767 → False := by
  apply chunk_sound C 5 [2147483647,1073733343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n64 C
  · exact n65 C

private theorem n67 {P} (C : Data 274177 P) : State P [259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [259979263,33554167,16777183,155383,8191,223] 259979263 → False := by
  apply chunk_sound C 6 [1073733343,489131767] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n63 C
  · exact n66 C

private theorem n68 {P} (C : Data 274177 P) : State P [33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [33554167,16777183,155383,126943,8191,223] 33554167 → False := by
  apply chunk_sound C 7 [233803903,1073733343,489131767,259979263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n59 C
  · exact n60 C
  · exact n62 C
  · exact n67 C

private theorem n69 {P} (C : Data 274177 P) : State P [16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [16777183,4194271,155383,126943,8191,223] 16777183 → False := by
  apply chunk_sound C 8 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n68 C

private theorem n70 {P} (C : Data 274177 P) : State P [4194271,524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [4194271,524287,155383,126943,8191,223] 4194271 → False := by
  apply chunk_sound C 9 [33554167,16248703,16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n49 C
  · exact n58 C
  · exact n69 C

private theorem n71 {P} (C : Data 274177 P) : State P [524287,155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [524287,155383,131071,126943,8191,223] 524287 → False := by
  apply chunk_sound C 10 [16248703,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n48 C
  · exact n70 C

private theorem n72 {P} (C : Data 274177 P) : State P [155383,131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [155383,131071,126943,8191,223] 155383 → False := by
  apply chunk_sound C 11 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n71 C

private theorem n73 {P} (C : Data 274177 P) : State P [131071,126943,19423,8191,3967,607,3,5,7,19,31,223] [131071,126943,19423,8191,223] 131071 → False := by
  apply chunk_sound C 13 [524287,262111,155383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n27 C
  · exact n47 C
  · exact n72 C

private theorem n74 {P} (C : Data 274177 P) : State P [126943,19423,8191,3967,607,3,5,7,19,31,223] [126943,19423,8191,223] 126943 → False := by
  apply chunk_sound C 14 [155383,131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n26 C
  · exact n73 C

private theorem n75 {P} (C : Data 274177 P) : State P [19423,8191,3967,607,3,5,7,19,31,223] [19423,8191,3967,223] 19423 → False := by
  apply chunk_sound C 15 [524287,155383,131071,126943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n7 C
  · exact n9 C
  · exact n25 C
  · exact n74 C

private theorem n76 {P} (C : Data 274177 P) : State P [8191,3967,607,3,5,7,19,31,223] [8191,3967,607,223] 8191 → False := by
  apply chunk_sound C 16 [16381,19423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n6 C
  · exact n75 C

private theorem n77 {P} (C : Data 274177 P) : State P [3967,607,3,5,7,19,31,223] [3967,607,223] 3967 → False := by
  apply chunk_sound C 17 [7933,8191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n3 C
  · exact n76 C

private theorem n78 {P} (C : Data 274177 P) : State P [607,3,5,7,19,31,223] [607,31,223] 607 → False := by
  apply chunk_sound C 18 [3967] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n77 C

private theorem n79 {P} (C : Data 274177 P) : State P [3,5,7,19,31,223] [19,31,223] 1 → False := by
  apply chunk_sound C 19 [607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n78 C

private theorem n80 {P} (C : Data 137089 P) : State P [1015423,524287,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [1015423,524287,131071,19423,223] 1015423 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n81 {P} (C : Data 137089 P) : State P [524287,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [524287,131071,19423,7933,223] 524287 → False := by
  apply chunk_sound C 7 [1015423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n80 C

private theorem n82 {P} (C : Data 137089 P) : State P [16777183,4386847,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,155383,131071,7933,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n83 {P} (C : Data 137089 P) : State P [4386847,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [4386847,524287,155383,131071,7933,223] 4386847 → False := by
  apply chunk_sound C 5 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n82 C

private theorem n84 {P} (C : Data 137089 P) : State P [61141693,33554167,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [61141693,33554167,4386847,524287,155383,7933] 61141693 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n85 {P} (C : Data 137089 P) : State P [33554167,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [33554167,4386847,524287,155383,7933,223] 33554167 → False := by
  apply chunk_sound C 5 [61141693] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n84 C

private theorem n86 {P} (C : Data 137089 P) : State P [61141693,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [61141693,16777183,4386847,4194271,155383,7933] 61141693 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n87 {P} (C : Data 137089 P) : State P [140379103,116916223,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [140379103,116916223,33554167,16777183,155383,7933] 140379103 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n88 {P} (C : Data 137089 P) : State P [116916223,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [116916223,33554167,16777183,4386847,155383,7933] 116916223 → False := by
  apply chunk_sound C 7 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n87 C

private theorem n89 {P} (C : Data 137089 P) : State P [280758271,140379103,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,33554167,16777183,155383,7933,223] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n90 {P} (C : Data 137089 P) : State P [140379103,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [140379103,33554167,16777183,155383,7933,223] 140379103 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n89 C

private theorem n91 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,61141693,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,61141693,33554167,16777183,155383,7933] 561516541 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n92 {P} (C : Data 137089 P) : State P [280758271,140379103,61141693,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,61141693,33554167,16777183,155383,7933] 280758271 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n91 C

private theorem n93 {P} (C : Data 137089 P) : State P [140379103,61141693,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [140379103,61141693,33554167,16777183,155383,7933] 140379103 → False := by
  apply chunk_sound C 7 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n92 C

private theorem n94 {P} (C : Data 137089 P) : State P [61141693,33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [61141693,33554167,16777183,4386847,155383,7933] 61141693 → False := by
  apply chunk_sound C 8 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n93 C

private theorem n95 {P} (C : Data 137089 P) : State P [33554167,16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [33554167,16777183,4386847,155383,7933,223] 33554167 → False := by
  apply chunk_sound C 9 [116916223,140379103,61141693] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n88 C
  · exact n90 C
  · exact n94 C

private theorem n96 {P} (C : Data 137089 P) : State P [16777183,4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,4194271,155383,7933,223] 16777183 → False := by
  apply chunk_sound C 10 [61141693,33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n86 C
  · exact n95 C

private theorem n97 {P} (C : Data 137089 P) : State P [4386847,4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,524287,155383,7933,223] 4386847 → False := by
  apply chunk_sound C 11 [33554167,16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n85 C
  · exact n96 C

private theorem n98 {P} (C : Data 137089 P) : State P [4194271,524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [4194271,524287,155383,7933,223] 4194271 → False := by
  apply chunk_sound C 12 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n97 C

private theorem n99 {P} (C : Data 137089 P) : State P [524287,155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [524287,155383,131071,7933,223] 524287 → False := by
  apply chunk_sound C 13 [4386847,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n83 C
  · exact n98 C

private theorem n100 {P} (C : Data 137089 P) : State P [155383,131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [155383,131071,7933,223] 155383 → False := by
  apply chunk_sound C 14 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n99 C

private theorem n101 {P} (C : Data 137089 P) : State P [131071,19423,7933,3967,607,3,5,7,19,31,223,274177] [131071,19423,7933,223] 131071 → False := by
  apply chunk_sound C 15 [524287,155383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n81 C
  · exact n100 C

private theorem n102 {P} (C : Data 137089 P) : State P [19423,7933,3967,607,3,5,7,19,31,223,274177] [19423,7933,223] 19423 → False := by
  apply chunk_sound C 16 [131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n101 C

private theorem n103 {P} (C : Data 137089 P) : State P [7933,3967,607,3,5,7,19,31,223,274177] [7933,607,223] 7933 → False := by
  apply chunk_sound C 17 [19423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n102 C

private theorem n104 {P} (C : Data 137089 P) : State P [262111,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,19423,3967,223] 262111 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n105 {P} (C : Data 137089 P) : State P [1048447,524287,155383,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,524287,155383,3967,223] 1048447 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n106 {P} (C : Data 137089 P) : State P [524287,155383,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,155383,8191,3967,223] 524287 → False := by
  apply chunk_sound C 6 [1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n105 C

private theorem n107 {P} (C : Data 137089 P) : State P [524221,262111,155383,19423,8191,3967,607,3,5,7,19,31,223,274177] [524221,155383,3967,223] 524221 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n108 {P} (C : Data 137089 P) : State P [262111,155383,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,155383,3967,223] 262111 → False := by
  apply chunk_sound C 7 [524221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n107 C

private theorem n109 {P} (C : Data 137089 P) : State P [155383,19423,8191,3967,607,3,5,7,19,31,223,274177] [155383,8191,3967,223] 155383 → False := by
  apply chunk_sound C 8 [524287,262111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n106 C
  · exact n108 C

private theorem n110 {P} (C : Data 137089 P) : State P [262111,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,126943,19423,223] 262111 → False := by
  exact sound C 8 _ _ _ (by decide +kernel)

private theorem n111 {P} (C : Data 137089 P) : State P [1048447,524287,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,524287,155383,126943,223] 1048447 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n112 {P} (C : Data 137089 P) : State P [524287,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,155383,126943,8191,223] 524287 → False := by
  apply chunk_sound C 6 [1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n111 C

private theorem n113 {P} (C : Data 137089 P) : State P [4386847,524221,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,524221,155383,126943,223] 4386847 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n114 {P} (C : Data 137089 P) : State P [524221,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [524221,155383,126943,223] 524221 → False := by
  apply chunk_sound C 6 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n113 C

private theorem n115 {P} (C : Data 137089 P) : State P [61141693,16777183,4386847,524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [61141693,16777183,4386847,262111,155383,126943] 61141693 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n116 {P} (C : Data 137089 P) : State P [16777183,4386847,524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,262111,155383,126943,223] 16777183 → False := by
  apply chunk_sound C 5 [61141693] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n115 C

private theorem n117 {P} (C : Data 137089 P) : State P [16777183,16248703,4386847,524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248703,4386847,262111,155383,223] 16777183 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n118 {P} (C : Data 137089 P) : State P [16248703,4386847,524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16248703,4386847,524287,262111,155383,223] 16248703 → False := by
  apply chunk_sound C 6 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n117 C

private theorem n119 {P} (C : Data 137089 P) : State P [4386847,524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,524287,262111,155383,126943,223] 4386847 → False := by
  apply chunk_sound C 7 [16777183,16248703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n116 C
  · exact n118 C

private theorem n120 {P} (C : Data 137089 P) : State P [524287,262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,262111,155383,126943,223] 524287 → False := by
  apply chunk_sound C 8 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n119 C

private theorem n121 {P} (C : Data 137089 P) : State P [262111,155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,155383,126943,223] 262111 → False := by
  apply chunk_sound C 9 [524221,524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n114 C
  · exact n120 C

private theorem n122 {P} (C : Data 137089 P) : State P [155383,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [155383,126943,8191,223] 155383 → False := by
  apply chunk_sound C 10 [524287,262111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n112 C
  · exact n121 C

private theorem n123 {P} (C : Data 137089 P) : State P [2096893,1048447,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,131071,126943,19423,223] 2096893 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n124 {P} (C : Data 137089 P) : State P [1048447,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,131071,126943,19423,223] 1048447 → False := by
  apply chunk_sound C 7 [2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n123 C

private theorem n125 {P} (C : Data 137089 P) : State P [4386847,4194271,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,262111,126943,19423,223] 4386847 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n126 {P} (C : Data 137089 P) : State P [4194271,262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,262111,126943,19423,223] 4194271 → False := by
  apply chunk_sound C 7 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n125 C

private theorem n127 {P} (C : Data 137089 P) : State P [262111,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,131071,126943,19423,223] 262111 → False := by
  apply chunk_sound C 8 [4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n126 C

private theorem n128 {P} (C : Data 137089 P) : State P [4194271,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,524287,126943,19423,8191,223] 4194271 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n129 {P} (C : Data 137089 P) : State P [4194271,1048573,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,1048573,126943,19423,8191,223] 4194271 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n130 {P} (C : Data 137089 P) : State P [1048573,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,131071,126943,19423,8191,223] 1048573 → False := by
  apply chunk_sound C 7 [4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n129 C

private theorem n131 {P} (C : Data 137089 P) : State P [4386847,4194271,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,1048447,524287,126943,19423,223] 4386847 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n132 {P} (C : Data 137089 P) : State P [4194271,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,1048447,524287,126943,19423,223] 4194271 → False := by
  apply chunk_sound C 7 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n131 C

private theorem n133 {P} (C : Data 137089 P) : State P [8662657,4386847,4194271,2096893,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [8662657,4386847,4194271,2096893,524287,126943] 8662657 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n134 {P} (C : Data 137089 P) : State P [4386847,4194271,2096893,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,2096893,524287,126943,19423,223] 4386847 → False := by
  apply chunk_sound C 6 [8662657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n133 C

private theorem n135 {P} (C : Data 137089 P) : State P [4194271,2096893,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,2096893,524287,126943,19423,223] 4194271 → False := by
  apply chunk_sound C 7 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n134 C

private theorem n136 {P} (C : Data 137089 P) : State P [2096893,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,524287,131071,126943,19423,223] 2096893 → False := by
  apply chunk_sound C 8 [4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n135 C

private theorem n137 {P} (C : Data 137089 P) : State P [4386847,4194271,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,1048573,1048447,126943,19423,223] 4386847 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n138 {P} (C : Data 137089 P) : State P [4194271,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,1048573,1048447,126943,19423,223] 4194271 → False := by
  apply chunk_sound C 7 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n137 C

private theorem n139 {P} (C : Data 137089 P) : State P [16248703,4386847,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16248703,4386847,2096893,1048573,131071,19423,223] 16248703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n140 {P} (C : Data 137089 P) : State P [8662657,4386847,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [8662657,4386847,2096893,1048573,131071,126943] 8662657 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n141 {P} (C : Data 137089 P) : State P [4386847,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,2096893,1048573,131071,126943,19423,223] 4386847 → False := by
  apply chunk_sound C 7 [16248703,8662657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n139 C
  · exact n140 C

private theorem n142 {P} (C : Data 137089 P) : State P [33554167,16248703,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16248703,4386847,2096893,1048573,19423,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n143 {P} (C : Data 137089 P) : State P [16248703,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16248703,4386847,4194271,2096893,1048573,19423,223] 16248703 → False := by
  apply chunk_sound C 5 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n142 C

private theorem n144 {P} (C : Data 137089 P) : State P [61141693,33554167,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [61141693,33554167,4386847,2096893,1048573,126943,19423] 61141693 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n145 {P} (C : Data 137089 P) : State P [33554167,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,4386847,2096893,1048573,126943,19423,223] 33554167 → False := by
  apply chunk_sound C 5 [61141693] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n144 C

private theorem n146 {P} (C : Data 137089 P) : State P [140379103,33554167,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,33554167,8662657,2096893,1048573,126943] 140379103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n147 {P} (C : Data 137089 P) : State P [33554167,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,8662657,4386847,2096893,1048573,126943] 33554167 → False := by
  apply chunk_sound C 6 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n146 C

private theorem n148 {P} (C : Data 137089 P) : State P [140379103,33554167,17325313,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,33554167,17325313,2096893,1048573,126943] 140379103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n149 {P} (C : Data 137089 P) : State P [33554167,17325313,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,17325313,4386847,2096893,1048573,126943] 33554167 → False := by
  apply chunk_sound C 6 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n148 C

private theorem n150 {P} (C : Data 137089 P) : State P [17325313,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [17325313,4386847,4194271,2096893,1048573,126943] 17325313 → False := by
  apply chunk_sound C 7 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n149 C

private theorem n151 {P} (C : Data 137089 P) : State P [140379103,33554167,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,33554167,16248703,8662657,2096893,1048573] 140379103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n152 {P} (C : Data 137089 P) : State P [33554167,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16248703,8662657,4386847,2096893,1048573] 33554167 → False := by
  apply chunk_sound C 6 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n151 C

private theorem n153 {P} (C : Data 137089 P) : State P [280758271,140379103,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,17325313,16248703,4194271,2096893,1048573] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n154 {P} (C : Data 137089 P) : State P [140379103,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,17325313,16248703,4194271,2096893,1048573] 140379103 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n153 C

private theorem n155 {P} (C : Data 137089 P) : State P [140379103,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,33554167,17325313,16248703,2096893,1048573] 140379103 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n156 {P} (C : Data 137089 P) : State P [1073733343,280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1073733343,280758271,17325313,16248703,4386847,2096893,1048573] 1073733343 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n157 {P} (C : Data 137089 P) : State P [2079833983,561516541,280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [2079833983,561516541,33554167,17325313,4386847,2096893,1048573] 2079833983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n158 {P} (C : Data 137089 P) : State P [2079833983,1073733343,561516541,280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [2079833983,1073733343,561516541,17325313,4386847,2096893,1048573] 2079833983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n159 {P} (C : Data 137089 P) : State P [1073733343,561516541,280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1073733343,561516541,17325313,16248703,4386847,2096893,1048573] 1073733343 → False := by
  apply chunk_sound C 5 [2079833983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n158 C

private theorem n160 {P} (C : Data 137089 P) : State P [561516541,280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,33554167,17325313,16248703,4386847,2096893,1048573] 561516541 → False := by
  apply chunk_sound C 6 [2079833983,1073733343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n157 C
  · exact n159 C

private theorem n161 {P} (C : Data 137089 P) : State P [280758271,33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,33554167,17325313,16248703,4386847,2096893,1048573] 280758271 → False := by
  apply chunk_sound C 7 [1073733343,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n156 C
  · exact n160 C

private theorem n162 {P} (C : Data 137089 P) : State P [33554167,17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,17325313,16248703,4386847,2096893,1048573] 33554167 → False := by
  apply chunk_sound C 8 [140379103,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n155 C
  · exact n161 C

private theorem n163 {P} (C : Data 137089 P) : State P [17325313,16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [17325313,16248703,4386847,4194271,2096893,1048573] 17325313 → False := by
  apply chunk_sound C 9 [140379103,33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n154 C
  · exact n162 C

private theorem n164 {P} (C : Data 137089 P) : State P [16248703,8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [16248703,8662657,4386847,4194271,2096893,1048573] 16248703 → False := by
  apply chunk_sound C 10 [33554167,17325313] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n152 C
  · exact n163 C

private theorem n165 {P} (C : Data 137089 P) : State P [8662657,4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [8662657,4386847,4194271,2096893,1048573,126943] 8662657 → False := by
  apply chunk_sound C 11 [33554167,17325313,16248703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n147 C
  · exact n150 C
  · exact n164 C

private theorem n166 {P} (C : Data 137089 P) : State P [4386847,4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,2096893,1048573,126943,19423,223] 4386847 → False := by
  apply chunk_sound C 12 [16248703,33554167,8662657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n143 C
  · exact n145 C
  · exact n165 C

private theorem n167 {P} (C : Data 137089 P) : State P [4194271,2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,2096893,1048573,126943,19423,223] 4194271 → False := by
  apply chunk_sound C 13 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n166 C

private theorem n168 {P} (C : Data 137089 P) : State P [2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,1048573,131071,126943,19423,223] 2096893 → False := by
  apply chunk_sound C 14 [4386847,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n141 C
  · exact n167 C

private theorem n169 {P} (C : Data 137089 P) : State P [1048573,1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,1048447,131071,126943,19423,223] 1048573 → False := by
  apply chunk_sound C 15 [4194271,2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n138 C
  · exact n168 C

private theorem n170 {P} (C : Data 137089 P) : State P [1048447,524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,524287,131071,126943,19423,223] 1048447 → False := by
  apply chunk_sound C 16 [4194271,2096893,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n132 C
  · exact n136 C
  · exact n169 C

private theorem n171 {P} (C : Data 137089 P) : State P [524287,131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,131071,126943,19423,8191,223] 524287 → False := by
  apply chunk_sound C 17 [4194271,1048573,1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n128 C
  · exact n130 C
  · exact n170 C

private theorem n172 {P} (C : Data 137089 P) : State P [131071,126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [131071,126943,19423,8191,223] 131071 → False := by
  apply chunk_sound C 18 [1048447,262111,524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n124 C
  · exact n127 C
  · exact n171 C

private theorem n173 {P} (C : Data 137089 P) : State P [126943,19423,8191,3967,607,3,5,7,19,31,223,274177] [126943,19423,8191,223] 126943 → False := by
  apply chunk_sound C 19 [262111,155383,131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n110 C
  · exact n122 C
  · exact n172 C

private theorem n174 {P} (C : Data 137089 P) : State P [1048447,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,131071,19423,3967,223] 1048447 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n175 {P} (C : Data 137089 P) : State P [1048573,1048447,524287,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,1048447,131071,19423,3967,223] 1048573 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n176 {P} (C : Data 137089 P) : State P [1048447,524287,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,524287,131071,19423,3967,223] 1048447 → False := by
  apply chunk_sound C 7 [1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n175 C

private theorem n177 {P} (C : Data 137089 P) : State P [524287,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,131071,19423,8191,3967,223] 524287 → False := by
  apply chunk_sound C 8 [1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n176 C

private theorem n178 {P} (C : Data 137089 P) : State P [1048573,524287,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,262111,131071,19423,3967,223] 1048573 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n179 {P} (C : Data 137089 P) : State P [524287,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,262111,131071,19423,3967,223] 524287 → False := by
  apply chunk_sound C 6 [1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n178 C

private theorem n180 {P} (C : Data 137089 P) : State P [2031103,1048573,524287,524221,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,1048573,524221,131071,19423,223] 2031103 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n181 {P} (C : Data 137089 P) : State P [1048573,524287,524221,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,524221,131071,19423,3967,223] 1048573 → False := by
  apply chunk_sound C 7 [2031103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n180 C

private theorem n182 {P} (C : Data 137089 P) : State P [524287,524221,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,524221,131071,19423,3967,223] 524287 → False := by
  apply chunk_sound C 8 [1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n181 C

private theorem n183 {P} (C : Data 137089 P) : State P [524221,262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524221,131071,19423,3967,223] 524221 → False := by
  apply chunk_sound C 9 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n182 C

private theorem n184 {P} (C : Data 137089 P) : State P [262111,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,131071,19423,3967,223] 262111 → False := by
  apply chunk_sound C 10 [524287,524221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n179 C
  · exact n183 C

private theorem n185 {P} (C : Data 137089 P) : State P [1769281,1048447,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,1048447,155383,131071] 1769281 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n186 {P} (C : Data 137089 P) : State P [1048447,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,155383,131071,3967,223] 1048447 → False := by
  apply chunk_sound C 6 [1769281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n185 C

private theorem n187 {P} (C : Data 137089 P) : State P [2031103,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,524287,155383,131071,8191,223] 2031103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n188 {P} (C : Data 137089 P) : State P [1048573,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,155383,131071,8191,3967,223] 1048573 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n189 {P} (C : Data 137089 P) : State P [2096893,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,524287,155383,131071,3967,223] 2096893 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n190 {P} (C : Data 137089 P) : State P [2096893,2031103,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,2031103,524287,155383,131071,223] 2096893 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n191 {P} (C : Data 137089 P) : State P [2031103,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,1048447,524287,155383,131071,223] 2031103 → False := by
  apply chunk_sound C 7 [2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n190 C

private theorem n192 {P} (C : Data 137089 P) : State P [2096893,1769281,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,1769281,524287,155383,131071] 2096893 → False := by
  exact sound C 7 _ _ _ (by decide +kernel)

private theorem n193 {P} (C : Data 137089 P) : State P [1769281,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,1048447,524287,155383,131071] 1769281 → False := by
  apply chunk_sound C 8 [2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n192 C

private theorem n194 {P} (C : Data 137089 P) : State P [2096893,2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,2031103,1048573,155383,131071,223] 2096893 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n195 {P} (C : Data 137089 P) : State P [2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,1048573,1048447,155383,131071,223] 2031103 → False := by
  apply chunk_sound C 7 [2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n194 C

private theorem n196 {P} (C : Data 137089 P) : State P [2096893,1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2096893,1769281,1048573,155383,131071] 2096893 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n197 {P} (C : Data 137089 P) : State P [1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,1048573,1048447,155383,131071] 1769281 → False := by
  apply chunk_sound C 7 [2096893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n196 C

private theorem n198 {P} (C : Data 137089 P) : State P [1048573,1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048573,1048447,155383,131071,3967,223] 1048573 → False := by
  apply chunk_sound C 8 [2031103,1769281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n195 C
  · exact n197 C

private theorem n199 {P} (C : Data 137089 P) : State P [1048447,524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1048447,524287,155383,131071,3967,223] 1048447 → False := by
  apply chunk_sound C 9 [2096893,2031103,1769281,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n189 C
  · exact n191 C
  · exact n193 C
  · exact n198 C

private theorem n200 {P} (C : Data 137089 P) : State P [524287,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,155383,131071,8191,3967,223] 524287 → False := by
  apply chunk_sound C 10 [2031103,1048573,1048447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n187 C
  · exact n188 C
  · exact n199 C

private theorem n201 {P} (C : Data 137089 P) : State P [1769281,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,262111,155383,131071] 1769281 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n202 {P} (C : Data 137089 P) : State P [14154247,1769281,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [14154247,524221,155383,131071] 14154247 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n203 {P} (C : Data 137089 P) : State P [1769281,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,524221,155383,131071] 1769281 → False := by
  apply chunk_sound C 7 [14154247] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n202 C

private theorem n204 {P} (C : Data 137089 P) : State P [33554167,4386847,4194271,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,4386847,524221,155383,3967,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n205 {P} (C : Data 137089 P) : State P [4386847,4194271,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,524221,155383,3967,223] 4386847 → False := by
  apply chunk_sound C 6 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n204 C

private theorem n206 {P} (C : Data 137089 P) : State P [4194271,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,524221,155383,3967,223] 4194271 → False := by
  apply chunk_sound C 7 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n205 C

private theorem n207 {P} (C : Data 137089 P) : State P [116916223,4194271,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4194271,2031103,524221,155383] 116916223 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n208 {P} (C : Data 137089 P) : State P [280758271,4194271,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,4194271,2031103,524221,155383,223] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n209 {P} (C : Data 137089 P) : State P [4194271,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,2031103,524221,155383,223] 4194271 → False := by
  apply chunk_sound C 7 [116916223,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n207 C
  · exact n208 C

private theorem n210 {P} (C : Data 137089 P) : State P [140379103,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,2031103,524221,155383,131071,223] 140379103 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n211 {P} (C : Data 137089 P) : State P [140379103,116916223,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,116916223,2031103,524221,155383,131071] 140379103 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n212 {P} (C : Data 137089 P) : State P [116916223,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4386847,2031103,524221,155383,131071] 116916223 → False := by
  apply chunk_sound C 7 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n211 C

private theorem n213 {P} (C : Data 137089 P) : State P [280758271,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,61141693,4386847,2031103,524221,155383,131071] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n214 {P} (C : Data 137089 P) : State P [5091590143,2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [5091590143,2147483647,561516541,140379103,61141693,2031103,524221,131071] 5091590143 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n215 {P} (C : Data 137089 P) : State P [143747138551,4492132327,2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [143747138551,4492132327,2147483647,140379103,61141693,2031103,524221,155383] 143747138551 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n216 {P} (C : Data 137089 P) : State P [4492132327,2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,140379103,61141693,2031103,524221,155383,131071] 4492132327 → False := by
  apply chunk_sound C 4 [143747138551] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n215 C

private theorem n217 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,140379103,61141693,2031103,524221,155383,131071] 2147483647 → False := by
  apply chunk_sound C 5 [5091590143,4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n214 C
  · exact n216 C

private theorem n218 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,61141693,2031103,524221,155383,131071] 561516541 → False := by
  apply chunk_sound C 6 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n217 C

private theorem n219 {P} (C : Data 137089 P) : State P [280758271,140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,61141693,2031103,524221,155383,131071] 280758271 → False := by
  apply chunk_sound C 7 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n218 C

private theorem n220 {P} (C : Data 137089 P) : State P [140379103,61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,61141693,2031103,524221,155383,131071] 140379103 → False := by
  apply chunk_sound C 8 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n219 C

private theorem n221 {P} (C : Data 137089 P) : State P [61141693,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [61141693,4386847,2031103,524221,155383,131071] 61141693 → False := by
  apply chunk_sound C 9 [280758271,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n213 C
  · exact n220 C

private theorem n222 {P} (C : Data 137089 P) : State P [561516541,280758271,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,67108351,4386847,2031103,524221,155383,223] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n223 {P} (C : Data 137089 P) : State P [561516541,536866807,280758271,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,536866807,4386847,2031103,524221,155383,223] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n224 {P} (C : Data 137089 P) : State P [536866807,280758271,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,4386847,2031103,524221,155383,223] 536866807 → False := by
  apply chunk_sound C 5 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n223 C

private theorem n225 {P} (C : Data 137089 P) : State P [280758271,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,67108351,4386847,2031103,524221,155383,223] 280758271 → False := by
  apply chunk_sound C 6 [561516541,536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n222 C
  · exact n224 C

private theorem n226 {P} (C : Data 137089 P) : State P [561516541,280758271,116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,116916223,67108351,4386847,2031103,524221,155383] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n227 {P} (C : Data 137089 P) : State P [5091590143,2147483647,536866807,280758271,116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [5091590143,2147483647,536866807,280758271,116916223,4386847,2031103,524221] 5091590143 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n228 {P} (C : Data 137089 P) : State P [2147483647,536866807,280758271,116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,536866807,280758271,116916223,4386847,2031103,524221,155383] 2147483647 → False := by
  apply chunk_sound C 6 [5091590143] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n227 C

private theorem n229 {P} (C : Data 137089 P) : State P [536866807,280758271,116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,116916223,4386847,2031103,524221,155383] 536866807 → False := by
  apply chunk_sound C 7 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n228 C

private theorem n230 {P} (C : Data 137089 P) : State P [280758271,116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,116916223,67108351,4386847,2031103,524221,155383] 280758271 → False := by
  apply chunk_sound C 8 [561516541,536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n226 C
  · exact n229 C

private theorem n231 {P} (C : Data 137089 P) : State P [116916223,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,67108351,4386847,2031103,524221,155383] 116916223 → False := by
  apply chunk_sound C 9 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n230 C

private theorem n232 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,140379103,67108351,2031103,524221,155383,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n233 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,67108351,2031103,524221,155383,223] 561516541 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n232 C

private theorem n234 {P} (C : Data 137089 P) : State P [561516541,536866807,280758271,140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,536866807,140379103,2031103,524221,155383,223] 561516541 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n235 {P} (C : Data 137089 P) : State P [536866807,280758271,140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,140379103,2031103,524221,155383,223] 536866807 → False := by
  apply chunk_sound C 4 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n234 C

private theorem n236 {P} (C : Data 137089 P) : State P [280758271,140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,67108351,2031103,524221,155383,223] 280758271 → False := by
  apply chunk_sound C 5 [561516541,536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n233 C
  · exact n235 C

private theorem n237 {P} (C : Data 137089 P) : State P [140379103,67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,67108351,2031103,524221,155383,223] 140379103 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n236 C

private theorem n238 {P} (C : Data 137089 P) : State P [67108351,4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [67108351,4386847,2031103,524221,155383,223] 67108351 → False := by
  apply chunk_sound C 10 [280758271,116916223,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n225 C
  · exact n231 C
  · exact n237 C

private theorem n239 {P} (C : Data 137089 P) : State P [4386847,2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,2031103,524221,155383,131071,223] 4386847 → False := by
  apply chunk_sound C 11 [140379103,116916223,61141693,67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n210 C
  · exact n212 C
  · exact n221 C
  · exact n238 C

private theorem n240 {P} (C : Data 137089 P) : State P [2031103,524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,524221,155383,131071,223] 2031103 → False := by
  apply chunk_sound C 12 [4194271,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n209 C
  · exact n239 C

private theorem n241 {P} (C : Data 137089 P) : State P [524221,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524221,155383,131071,3967,223] 524221 → False := by
  apply chunk_sound C 13 [1769281,4194271,2031103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n203 C
  · exact n206 C
  · exact n240 C

private theorem n242 {P} (C : Data 137089 P) : State P [16777183,4386847,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,262111,155383,131071,3967,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n243 {P} (C : Data 137089 P) : State P [4386847,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,524287,262111,155383,131071,3967,223] 4386847 → False := by
  apply chunk_sound C 5 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n242 C

private theorem n244 {P} (C : Data 137089 P) : State P [16777183,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,1769281,262111,155383,131071] 16777183 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n245 {P} (C : Data 137089 P) : State P [280758271,67108351,28308493,16777183,14154247,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,67108351,28308493,16777183,262111,155383] 280758271 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n246 {P} (C : Data 137089 P) : State P [67108351,28308493,16777183,14154247,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [67108351,28308493,16777183,262111,155383] 67108351 → False := by
  apply chunk_sound C 5 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n245 C

private theorem n247 {P} (C : Data 137089 P) : State P [28308493,16777183,14154247,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [28308493,16777183,262111,155383,131071] 28308493 → False := by
  apply chunk_sound C 6 [67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n246 C

private theorem n248 {P} (C : Data 137089 P) : State P [16777183,14154247,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,14154247,262111,155383,131071] 16777183 → False := by
  apply chunk_sound C 7 [28308493] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n247 C

private theorem n249 {P} (C : Data 137089 P) : State P [14154247,1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [14154247,524287,262111,155383,131071] 14154247 → False := by
  apply chunk_sound C 8 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n248 C

private theorem n250 {P} (C : Data 137089 P) : State P [1769281,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [1769281,524287,262111,155383,131071] 1769281 → False := by
  apply chunk_sound C 9 [16777183,14154247] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n244 C
  · exact n249 C

private theorem n251 {P} (C : Data 137089 P) : State P [33554167,16777183,4386847,4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16777183,4386847,262111,155383,3967,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n252 {P} (C : Data 137089 P) : State P [16777183,4386847,4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,4194271,262111,155383,3967,223] 16777183 → False := by
  apply chunk_sound C 5 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n251 C

private theorem n253 {P} (C : Data 137089 P) : State P [16777183,7077127,4386847,4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,7077127,4386847,4194271,262111,155383] 16777183 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n254 {P} (C : Data 137089 P) : State P [7077127,4386847,4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [7077127,4386847,4194271,524287,262111,155383] 7077127 → False := by
  apply chunk_sound C 7 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n253 C

private theorem n255 {P} (C : Data 137089 P) : State P [4386847,4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,524287,262111,155383,3967,223] 4386847 → False := by
  apply chunk_sound C 8 [16777183,7077127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n252 C
  · exact n254 C

private theorem n256 {P} (C : Data 137089 P) : State P [4194271,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,524287,262111,155383,3967,223] 4194271 → False := by
  apply chunk_sound C 9 [4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n255 C

private theorem n257 {P} (C : Data 137089 P) : State P [67108351,16777183,16248823,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [67108351,16777183,16248823,262111,155383,223] 67108351 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n258 {P} (C : Data 137089 P) : State P [16777183,16248823,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248823,262111,155383,131071,223] 16777183 → False := by
  apply chunk_sound C 6 [67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n257 C

private theorem n259 {P} (C : Data 137089 P) : State P [16248823,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [16248823,524287,262111,155383,131071,223] 16248823 → False := by
  apply chunk_sound C 7 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n258 C

private theorem n260 {P} (C : Data 137089 P) : State P [280758271,116916223,4194271,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,116916223,4194271,2031103,524287,262111,155383] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n261 {P} (C : Data 137089 P) : State P [116916223,4194271,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4194271,2031103,524287,262111,155383] 116916223 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n260 C

private theorem n262 {P} (C : Data 137089 P) : State P [561516541,280758271,4194271,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,4194271,2031103,524287,262111,155383,223] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n263 {P} (C : Data 137089 P) : State P [280758271,4194271,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,4194271,2031103,524287,262111,155383,223] 280758271 → False := by
  apply chunk_sound C 5 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n262 C

private theorem n264 {P} (C : Data 137089 P) : State P [4194271,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4194271,2031103,524287,262111,155383,223] 4194271 → False := by
  apply chunk_sound C 7 [116916223,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n261 C
  · exact n263 C

private theorem n265 {P} (C : Data 137089 P) : State P [280758271,140379103,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,2031103,524287,262111,155383,131071,223] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n266 {P} (C : Data 137089 P) : State P [140379103,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,2031103,524287,262111,155383,131071,223] 140379103 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n265 C

private theorem n267 {P} (C : Data 137089 P) : State P [280758271,140379103,116916223,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,116916223,2031103,524287,262111,155383,131071] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n268 {P} (C : Data 137089 P) : State P [140379103,116916223,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,116916223,2031103,524287,262111,155383,131071] 140379103 → False := by
  apply chunk_sound C 6 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n267 C

private theorem n269 {P} (C : Data 137089 P) : State P [116916223,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4386847,2031103,524287,262111,155383,131071] 116916223 → False := by
  apply chunk_sound C 7 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n268 C

private theorem n270 {P} (C : Data 137089 P) : State P [280758271,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,61141693,4386847,2031103,524287,262111,155383,131071] 280758271 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n271 {P} (C : Data 137089 P) : State P [5091590143,4492132327,2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [5091590143,4492132327,2147483647,140379103,61141693,2031103,524287,262111,131071] 5091590143 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n272 {P} (C : Data 137089 P) : State P [4492132327,2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,140379103,61141693,2031103,524287,262111,155383,131071] 4492132327 → False := by
  apply chunk_sound C 4 [5091590143] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n271 C

private theorem n273 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,140379103,61141693,2031103,524287,262111,155383,131071] 2147483647 → False := by
  apply chunk_sound C 5 [4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n272 C

private theorem n274 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,61141693,2031103,524287,262111,155383,131071] 561516541 → False := by
  apply chunk_sound C 6 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n273 C

private theorem n275 {P} (C : Data 137089 P) : State P [280758271,140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,61141693,2031103,524287,262111,155383,131071] 280758271 → False := by
  apply chunk_sound C 7 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n274 C

private theorem n276 {P} (C : Data 137089 P) : State P [140379103,61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,61141693,2031103,524287,262111,155383,131071] 140379103 → False := by
  apply chunk_sound C 8 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n275 C

private theorem n277 {P} (C : Data 137089 P) : State P [61141693,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [61141693,4386847,2031103,524287,262111,155383,131071] 61141693 → False := by
  apply chunk_sound C 9 [280758271,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n270 C
  · exact n276 C

private theorem n278 {P} (C : Data 137089 P) : State P [536866807,280758271,116916223,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,116916223,4386847,2031103,524287,262111,155383] 536866807 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n279 {P} (C : Data 137089 P) : State P [561516541,280758271,116916223,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,116916223,67108351,4386847,2031103,524287,262111,155383] 561516541 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n280 {P} (C : Data 137089 P) : State P [280758271,116916223,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,116916223,67108351,4386847,2031103,524287,262111,155383] 280758271 → False := by
  apply chunk_sound C 6 [536866807,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n278 C
  · exact n279 C

private theorem n281 {P} (C : Data 137089 P) : State P [116916223,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [116916223,67108351,4386847,2031103,524287,262111,155383] 116916223 → False := by
  apply chunk_sound C 7 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n280 C

private theorem n282 {P} (C : Data 137089 P) : State P [561516541,280758271,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,67108351,4386847,2031103,524287,262111,155383,223] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n283 {P} (C : Data 137089 P) : State P [2147483647,561516541,536866807,280758271,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,536866807,4386847,2031103,524287,262111,155383,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n284 {P} (C : Data 137089 P) : State P [561516541,536866807,280758271,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,536866807,4386847,2031103,524287,262111,155383,223] 561516541 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n283 C

private theorem n285 {P} (C : Data 137089 P) : State P [536866807,280758271,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,4386847,2031103,524287,262111,155383,223] 536866807 → False := by
  apply chunk_sound C 5 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n284 C

private theorem n286 {P} (C : Data 137089 P) : State P [280758271,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,67108351,4386847,2031103,524287,262111,155383,223] 280758271 → False := by
  apply chunk_sound C 6 [561516541,536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n282 C
  · exact n285 C

private theorem n287 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,140379103,67108351,2031103,524287,262111,155383,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n288 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,67108351,2031103,524287,262111,155383,223] 561516541 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n287 C

private theorem n289 {P} (C : Data 137089 P) : State P [2147483647,561516541,536866807,280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,536866807,140379103,2031103,524287,262111,155383,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n290 {P} (C : Data 137089 P) : State P [561516541,536866807,280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [561516541,536866807,140379103,2031103,524287,262111,155383,223] 561516541 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n289 C

private theorem n291 {P} (C : Data 137089 P) : State P [536866807,280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [536866807,280758271,140379103,2031103,524287,262111,155383,223] 536866807 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n290 C

private theorem n292 {P} (C : Data 137089 P) : State P [280758271,140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,67108351,2031103,524287,262111,155383,223] 280758271 → False := by
  apply chunk_sound C 7 [561516541,536866807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n288 C
  · exact n291 C

private theorem n293 {P} (C : Data 137089 P) : State P [140379103,67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [140379103,67108351,2031103,524287,262111,155383,223] 140379103 → False := by
  apply chunk_sound C 8 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n292 C

private theorem n294 {P} (C : Data 137089 P) : State P [67108351,4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [67108351,4386847,2031103,524287,262111,155383,223] 67108351 → False := by
  apply chunk_sound C 9 [116916223,280758271,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n281 C
  · exact n286 C
  · exact n293 C

private theorem n295 {P} (C : Data 137089 P) : State P [4386847,2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [4386847,2031103,524287,262111,155383,131071,223] 4386847 → False := by
  apply chunk_sound C 10 [140379103,116916223,61141693,67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n266 C
  · exact n269 C
  · exact n277 C
  · exact n294 C

private theorem n296 {P} (C : Data 137089 P) : State P [2031103,524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [2031103,524287,262111,155383,131071,223] 2031103 → False := by
  apply chunk_sound C 11 [16248823,4194271,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n259 C
  · exact n264 C
  · exact n295 C

private theorem n297 {P} (C : Data 137089 P) : State P [524287,262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [524287,262111,155383,131071,3967,223] 524287 → False := by
  apply chunk_sound C 12 [4386847,1769281,4194271,2031103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n243 C
  · exact n250 C
  · exact n256 C
  · exact n296 C

private theorem n298 {P} (C : Data 137089 P) : State P [262111,155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [262111,155383,131071,3967,223] 262111 → False := by
  apply chunk_sound C 14 [1769281,524221,524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n201 C
  · exact n241 C
  · exact n297 C

private theorem n299 {P} (C : Data 137089 P) : State P [155383,131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [155383,131071,8191,3967,223] 155383 → False := by
  apply chunk_sound C 15 [1048447,524287,262111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n186 C
  · exact n200 C
  · exact n298 C

private theorem n300 {P} (C : Data 137089 P) : State P [131071,19423,8191,3967,607,3,5,7,19,31,223,274177] [131071,19423,8191,3967,223] 131071 → False := by
  apply chunk_sound C 16 [1048447,524287,262111,155383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n174 C
  · exact n177 C
  · exact n184 C
  · exact n299 C

private theorem n301 {P} (C : Data 137089 P) : State P [19423,8191,3967,607,3,5,7,19,31,223,274177] [19423,8191,3967,223] 19423 → False := by
  apply chunk_sound C 20 [262111,155383,126943,131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n104 C
  · exact n109 C
  · exact n173 C
  · exact n300 C

private theorem n302 {P} (C : Data 137089 P) : State P [16248703,4386847,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248703,4386847,524287,16381,607,223] 16248703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n303 {P} (C : Data 137089 P) : State P [4386847,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,524287,126943,16381,607,223] 4386847 → False := by
  apply chunk_sound C 5 [16248703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n302 C

private theorem n304 {P} (C : Data 137089 P) : State P [19886533,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,1048573,126943,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n305 {P} (C : Data 137089 P) : State P [33548287,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,1048573,126943,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n306 {P} (C : Data 137089 P) : State P [19886533,16248703,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,16248703,1048573,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n307 {P} (C : Data 137089 P) : State P [33548287,16248703,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16248703,1048573,607,223] 33548287 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n308 {P} (C : Data 137089 P) : State P [16248703,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248703,1048573,16381,607,223] 16248703 → False := by
  apply chunk_sound C 5 [19886533,33548287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n306 C
  · exact n307 C

private theorem n309 {P} (C : Data 137089 P) : State P [1272971263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,4386847,1048573,126943,16381,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n310 {P} (C : Data 137089 P) : State P [2147477503,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,4386847,126943,16381,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n311 {P} (C : Data 137089 P) : State P [1272971263,467579263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,467579263,4386847,1048573,126943] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n312 {P} (C : Data 137089 P) : State P [467579263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,4386847,1048573,126943,607] 467579263 → False := by
  apply chunk_sound C 5 [1272971263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n311 C

private theorem n313 {P} (C : Data 137089 P) : State P [2147477503,318184543,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,318184543,4386847,126943,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n314 {P} (C : Data 137089 P) : State P [318184543,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,4386847,1048573,126943,223] 318184543 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n313 C

private theorem n315 {P} (C : Data 137089 P) : State P [2147483647,116916223,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,116916223,4386847,1048573,126943,16381,607] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n316 {P} (C : Data 137089 P) : State P [1272971263,116916223,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,116916223,4386847,1048573,126943,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n317 {P} (C : Data 137089 P) : State P [2147483647,2147477503,116916223,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,116916223,4386847,126943,16381,607] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n318 {P} (C : Data 137089 P) : State P [2147477503,116916223,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,116916223,4386847,126943,16381,607] 2147477503 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n317 C

private theorem n319 {P} (C : Data 137089 P) : State P [116916223,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4386847,1048573,126943,16381,607] 116916223 → False := by
  apply chunk_sound C 5 [2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n315 C
  · exact n316 C
  · exact n318 C

private theorem n320 {P} (C : Data 137089 P) : State P [2147477503,1272971263,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,140379103,126943,16381,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n321 {P} (C : Data 137089 P) : State P [1272971263,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,140379103,1048573,126943,16381,223] 1272971263 → False := by
  apply chunk_sound C 4 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n320 C

private theorem n322 {P} (C : Data 137089 P) : State P [4159668223,2147483647,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159668223,2147483647,140379103,1048573,16381,607,223] 4159668223 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n323 {P} (C : Data 137089 P) : State P [2147483647,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,140379103,1048573,126943,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 4 [4159668223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n322 C

private theorem n324 {P} (C : Data 137089 P) : State P [2147483647,2147477503,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,140379103,126943,16381,607,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n325 {P} (C : Data 137089 P) : State P [2147477503,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,140379103,126943,16381,607,223] 2147477503 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n324 C

private theorem n326 {P} (C : Data 137089 P) : State P [2147483647,318184543,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,318184543,140379103,1048573,126943,223] 2147483647 → False := by
  exact sound C 2 _ _ _ (by decide +kernel)

private theorem n327 {P} (C : Data 137089 P) : State P [318184543,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,140379103,1048573,126943,223] 318184543 → False := by
  apply chunk_sound C 3 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n326 C

private theorem n328 {P} (C : Data 137089 P) : State P [1272971263,467579263,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,467579263,140379103,1048573,126943] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n329 {P} (C : Data 137089 P) : State P [2147477503,467579263,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,467579263,140379103,126943,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n330 {P} (C : Data 137089 P) : State P [467579263,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,140379103,1048573,126943,607] 467579263 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n328 C
  · exact n329 C

private theorem n331 {P} (C : Data 137089 P) : State P [81455243263,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,280758271,140379103,1048573,126943,223] 81455243263 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n332 {P} (C : Data 137089 P) : State P [35937058687,34804977853,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,34804977853,140379103,1048573,16381,607,223] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n333 {P} (C : Data 137089 P) : State P [34804977853,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [34804977853,280758271,140379103,1048573,16381,607,223] 34804977853 → False := by
  apply chunk_sound C 4 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n332 C

private theorem n334 {P} (C : Data 137089 P) : State P [35937058687,20367540223,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,20367540223,140379103,1048573,126943,16381,223] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n335 {P} (C : Data 137089 P) : State P [20367540223,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [20367540223,280758271,140379103,1048573,126943,16381,223] 20367540223 → False := by
  apply chunk_sound C 4 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n334 C

private theorem n336 {P} (C : Data 137089 P) : State P [81455243263,35937058687,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,35937058687,140379103,1048573,126943,223] 81455243263 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n337 {P} (C : Data 137089 P) : State P [35937058687,280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,140379103,1048573,126943,16381,607,223] 35937058687 → False := by
  apply chunk_sound C 4 [81455243263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n336 C

private theorem n338 {P} (C : Data 137089 P) : State P [280758271,140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,1048573,126943,16381,607,223] 280758271 → False := by
  apply chunk_sound C 5 [81455243263,34804977853,20367540223,35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n331 C
  · exact n333 C
  · exact n335 C
  · exact n337 C

private theorem n339 {P} (C : Data 137089 P) : State P [140379103,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [140379103,1048573,126943,16381,607,223] 140379103 → False := by
  apply chunk_sound C 6 [1272971263,2147483647,2147477503,318184543,467579263,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n321 C
  · exact n323 C
  · exact n325 C
  · exact n327 C
  · exact n330 C
  · exact n338 C

private theorem n340 {P} (C : Data 137089 P) : State P [1272971263,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,259979263,4386847,1048573,16381,223] 1272971263 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n341 {P} (C : Data 137089 P) : State P [467579263,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,259979263,4386847,1048573,607] 467579263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n342 {P} (C : Data 137089 P) : State P [318184543,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,259979263,4386847,1048573,223] 318184543 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n343 {P} (C : Data 137089 P) : State P [2147477503,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,259979263,4386847,16381,607,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n344 {P} (C : Data 137089 P) : State P [318184543,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,280758271,259979263,4386847,1048573,223] 318184543 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n345 {P} (C : Data 137089 P) : State P [1272971263,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,280758271,259979263,4386847,1048573,16381,223] 1272971263 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n346 {P} (C : Data 137089 P) : State P [2147483647,467579263,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,467579263,280758271,259979263,4386847,1048573,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n347 {P} (C : Data 137089 P) : State P [2147483647,2147477503,467579263,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,467579263,280758271,259979263,4386847,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n348 {P} (C : Data 137089 P) : State P [2147477503,467579263,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,467579263,280758271,259979263,4386847,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n347 C

private theorem n349 {P} (C : Data 137089 P) : State P [467579263,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,280758271,259979263,4386847,1048573,607] 467579263 → False := by
  apply chunk_sound C 6 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n346 C
  · exact n348 C

private theorem n350 {P} (C : Data 137089 P) : State P [7482616927,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [7482616927,561516541,259979263,4386847,16381,607] 7482616927 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n351 {P} (C : Data 137089 P) : State P [4492132327,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,259979263,4386847,1048573,16381,607,223] 4492132327 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n352 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,259979263,4386847,16381,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n353 {P} (C : Data 137089 P) : State P [2147483647,1272971263,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,1272971263,561516541,259979263,4386847,1048573,16381,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n354 {P} (C : Data 137089 P) : State P [1272971263,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,259979263,4386847,1048573,16381,223] 1272971263 → False := by
  apply chunk_sound C 5 [2147477503,2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n352 C
  · exact n353 C

private theorem n355 {P} (C : Data 137089 P) : State P [7482616927,2147483647,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [7482616927,2147483647,561516541,259979263,4386847,16381,607] 7482616927 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n356 {P} (C : Data 137089 P) : State P [7482616927,4492132327,2147483647,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [7482616927,4492132327,2147483647,259979263,4386847,16381,607] 7482616927 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n357 {P} (C : Data 137089 P) : State P [4492132327,2147483647,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,259979263,4386847,1048573,16381,607,223] 4492132327 → False := by
  apply chunk_sound C 4 [7482616927] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n356 C

private theorem n358 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,259979263,4386847,1048573,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 5 [7482616927,4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n355 C
  · exact n357 C

private theorem n359 {P} (C : Data 137089 P) : State P [4492132327,2147477503,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147477503,259979263,4386847,16381,607,223] 4492132327 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n360 {P} (C : Data 137089 P) : State P [4492132327,2147483647,2147477503,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,2147477503,259979263,4386847,16381,607,223] 4492132327 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n361 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,259979263,4386847,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 4 [4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n360 C

private theorem n362 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,259979263,4386847,16381,607,223] 2147477503 → False := by
  apply chunk_sound C 5 [4492132327,2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n359 C
  · exact n361 C

private theorem n363 {P} (C : Data 137089 P) : State P [561516541,280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,259979263,4386847,1048573,16381,607,223] 561516541 → False := by
  apply chunk_sound C 6 [7482616927,4492132327,1272971263,2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n350 C
  · exact n351 C
  · exact n354 C
  · exact n358 C
  · exact n362 C

private theorem n364 {P} (C : Data 137089 P) : State P [280758271,259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,259979263,4386847,1048573,16381,607,223] 280758271 → False := by
  apply chunk_sound C 7 [2147477503,318184543,1272971263,467579263,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n343 C
  · exact n344 C
  · exact n345 C
  · exact n349 C
  · exact n363 C

private theorem n365 {P} (C : Data 137089 P) : State P [259979263,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [259979263,4386847,1048573,16381,607,223] 259979263 → False := by
  apply chunk_sound C 8 [1272971263,467579263,318184543,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n340 C
  · exact n341 C
  · exact n342 C
  · exact n364 C

private theorem n366 {P} (C : Data 137089 P) : State P [2147483647,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,280758271,4386847,1048573,126943,16381,607,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n367 {P} (C : Data 137089 P) : State P [2147477503,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,4386847,126943,16381,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n368 {P} (C : Data 137089 P) : State P [1272971263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,280758271,4386847,1048573,126943,16381,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n369 {P} (C : Data 137089 P) : State P [1272971263,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,467579263,280758271,4386847,1048573,126943] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n370 {P} (C : Data 137089 P) : State P [2147483647,561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,467579263,4386847,1048573,126943,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n371 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,467579263,4386847,126943,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n372 {P} (C : Data 137089 P) : State P [2147477503,561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,467579263,4386847,126943,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n371 C

private theorem n373 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,467579263,4386847,126943] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n374 {P} (C : Data 137089 P) : State P [1272971263,561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,467579263,4386847,1048573,126943] 1272971263 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n373 C

private theorem n375 {P} (C : Data 137089 P) : State P [561516541,467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,467579263,4386847,1048573,126943,607] 561516541 → False := by
  apply chunk_sound C 6 [2147483647,2147477503,1272971263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n370 C
  · exact n372 C
  · exact n374 C

private theorem n376 {P} (C : Data 137089 P) : State P [467579263,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,280758271,4386847,1048573,126943,607] 467579263 → False := by
  apply chunk_sound C 7 [1272971263,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n369 C
  · exact n375 C

private theorem n377 {P} (C : Data 137089 P) : State P [2147483647,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,318184543,280758271,4386847,1048573,126943,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n378 {P} (C : Data 137089 P) : State P [2147477503,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,318184543,280758271,4386847,126943,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n379 {P} (C : Data 137089 P) : State P [2545476343,561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2545476343,561516541,4386847,1048573,126943,223] 2545476343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n380 {P} (C : Data 137089 P) : State P [2545476343,2147483647,561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2545476343,2147483647,561516541,4386847,1048573,126943,223] 2545476343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n381 {P} (C : Data 137089 P) : State P [2147483647,561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,318184543,4386847,1048573,126943,223] 2147483647 → False := by
  apply chunk_sound C 5 [2545476343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n380 C

private theorem n382 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,318184543,4386847,126943,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n383 {P} (C : Data 137089 P) : State P [2147477503,561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,318184543,4386847,126943,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n382 C

private theorem n384 {P} (C : Data 137089 P) : State P [561516541,318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,318184543,4386847,1048573,126943,223] 561516541 → False := by
  apply chunk_sound C 6 [2545476343,2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n379 C
  · exact n381 C
  · exact n383 C

private theorem n385 {P} (C : Data 137089 P) : State P [318184543,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,280758271,4386847,1048573,126943,223] 318184543 → False := by
  apply chunk_sound C 7 [2147483647,2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n377 C
  · exact n378 C
  · exact n384 C

private theorem n386 {P} (C : Data 137089 P) : State P [4159668223,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159668223,561516541,4386847,1048573,16381,607,223] 4159668223 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n387 {P} (C : Data 137089 P) : State P [4159668223,2147483647,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159668223,2147483647,561516541,4386847,1048573,16381,607,223] 4159668223 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n388 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,4386847,1048573,126943,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 5 [4159668223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n387 C

private theorem n389 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,4386847,126943,16381,607,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n390 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,4386847,126943,16381,607,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n389 C

private theorem n391 {P} (C : Data 137089 P) : State P [2147483647,1272971263,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,1272971263,561516541,4386847,1048573,126943,16381,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n392 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,4386847,126943,16381,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n393 {P} (C : Data 137089 P) : State P [1272971263,561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,4386847,1048573,126943,16381,223] 1272971263 → False := by
  apply chunk_sound C 5 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n391 C
  · exact n392 C

private theorem n394 {P} (C : Data 137089 P) : State P [561516541,280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,4386847,1048573,126943,16381,607,223] 561516541 → False := by
  apply chunk_sound C 6 [4159668223,2147483647,2147477503,1272971263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n386 C
  · exact n388 C
  · exact n390 C
  · exact n393 C

private theorem n395 {P} (C : Data 137089 P) : State P [280758271,4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,4386847,1048573,126943,16381,607,223] 280758271 → False := by
  apply chunk_sound C 8 [2147483647,2147477503,1272971263,467579263,318184543,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n366 C
  · exact n367 C
  · exact n368 C
  · exact n376 C
  · exact n385 C
  · exact n394 C

private theorem n396 {P} (C : Data 137089 P) : State P [4386847,1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,1048573,126943,16381,607,223] 4386847 → False := by
  apply chunk_sound C 9 [1272971263,2147477503,467579263,318184543,116916223,140379103,259979263,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n309 C
  · exact n310 C
  · exact n312 C
  · exact n314 C
  · exact n319 C
  · exact n339 C
  · exact n365 C
  · exact n395 C

private theorem n397 {P} (C : Data 137089 P) : State P [1048573,524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [1048573,126943,16381,607,223] 1048573 → False := by
  apply chunk_sound C 10 [19886533,33548287,16248703,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n304 C
  · exact n305 C
  · exact n308 C
  · exact n396 C

private theorem n398 {P} (C : Data 137089 P) : State P [524287,126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [524287,126943,16381,607,223] 524287 → False := by
  apply chunk_sound C 11 [4386847,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n303 C
  · exact n397 C

private theorem n399 {P} (C : Data 137089 P) : State P [126943,16381,8191,3967,607,3,5,7,19,31,223,274177] [126943,16381,607,223] 126943 → False := by
  apply chunk_sound C 12 [524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n398 C

private theorem n400 {P} (C : Data 137089 P) : State P [1769281,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1769281,131071,16381,607] 1769281 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n401 {P} (C : Data 137089 P) : State P [2031103,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2031103,131071,16381,607,223] 2031103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n402 {P} (C : Data 137089 P) : State P [4386847,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,524287,131071,16381,3967,607,223] 4386847 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n403 {P} (C : Data 137089 P) : State P [16777183,4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4194271,16381,3967,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n404 {P} (C : Data 137089 P) : State P [7077127,4386847,4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [7077127,4386847,4194271,524287,16381,607] 7077127 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n405 {P} (C : Data 137089 P) : State P [33548287,16777183,4386847,4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16777183,4386847,4194271,3967,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n406 {P} (C : Data 137089 P) : State P [16777183,4386847,4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,4194271,16381,3967,607,223] 16777183 → False := by
  apply chunk_sound C 5 [33548287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n405 C

private theorem n407 {P} (C : Data 137089 P) : State P [4386847,4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,524287,16381,3967,607,223] 4386847 → False := by
  apply chunk_sound C 6 [7077127,16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n404 C
  · exact n406 C

private theorem n408 {P} (C : Data 137089 P) : State P [4194271,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4194271,524287,16381,3967,607,223] 4194271 → False := by
  apply chunk_sound C 7 [16777183,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n403 C
  · exact n407 C

private theorem n409 {P} (C : Data 137089 P) : State P [14154247,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [14154247,524287,131071,16381,607] 14154247 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n410 {P} (C : Data 137089 P) : State P [16777183,14154247,4386847,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,14154247,4386847,131071,16381,607] 16777183 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n411 {P} (C : Data 137089 P) : State P [14154247,4386847,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [14154247,4386847,524287,131071,16381,607] 14154247 → False := by
  apply chunk_sound C 6 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n410 C

private theorem n412 {P} (C : Data 137089 P) : State P [4386847,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,1769281,524287,131071,16381,607] 4386847 → False := by
  apply chunk_sound C 7 [14154247] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n411 C

private theorem n413 {P} (C : Data 137089 P) : State P [14154247,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [14154247,4194271,524287,16381,607] 14154247 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n414 {P} (C : Data 137089 P) : State P [33548287,16777183,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16777183,4386847,4194271,1769281,607] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n415 {P} (C : Data 137089 P) : State P [16777183,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,4194271,1769281,16381,607] 16777183 → False := by
  apply chunk_sound C 6 [33548287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n414 C

private theorem n416 {P} (C : Data 137089 P) : State P [28308493,14154247,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [28308493,4386847,4194271,524287,16381,607] 28308493 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n417 {P} (C : Data 137089 P) : State P [19886533,16777183,14154247,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,16777183,14154247,4386847,4194271] 19886533 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n418 {P} (C : Data 137089 P) : State P [28308493,16777183,14154247,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [28308493,16777183,4386847,4194271,16381,607] 28308493 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n419 {P} (C : Data 137089 P) : State P [16777183,14154247,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,14154247,4386847,4194271,16381,607] 16777183 → False := by
  apply chunk_sound C 6 [19886533,28308493] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n417 C
  · exact n418 C

private theorem n420 {P} (C : Data 137089 P) : State P [14154247,4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [14154247,4386847,4194271,524287,16381,607] 14154247 → False := by
  apply chunk_sound C 7 [28308493,16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n416 C
  · exact n419 C

private theorem n421 {P} (C : Data 137089 P) : State P [4386847,4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,1769281,524287,16381,607] 4386847 → False := by
  apply chunk_sound C 8 [16777183,14154247] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n415 C
  · exact n420 C

private theorem n422 {P} (C : Data 137089 P) : State P [4194271,1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4194271,1769281,524287,16381,607] 4194271 → False := by
  apply chunk_sound C 9 [14154247,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n413 C
  · exact n421 C

private theorem n423 {P} (C : Data 137089 P) : State P [1769281,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1769281,524287,131071,16381,607] 1769281 → False := by
  apply chunk_sound C 10 [14154247,4386847,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n409 C
  · exact n412 C
  · exact n422 C

private theorem n424 {P} (C : Data 137089 P) : State P [16777183,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,2031103,131071,16381,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n425 {P} (C : Data 137089 P) : State P [16777183,16248823,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248823,131071,16381,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n426 {P} (C : Data 137089 P) : State P [16248823,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248823,524287,131071,16381,607,223] 16248823 → False := by
  apply chunk_sound C 5 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n425 C

private theorem n427 {P} (C : Data 137089 P) : State P [16777183,4386847,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,2031103,131071,16381,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n428 {P} (C : Data 137089 P) : State P [16777183,16248823,4386847,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248823,4386847,131071,16381,607,223] 16777183 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n429 {P} (C : Data 137089 P) : State P [16248823,4386847,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248823,4386847,524287,131071,16381,607,223] 16248823 → False := by
  apply chunk_sound C 6 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n428 C

private theorem n430 {P} (C : Data 137089 P) : State P [4386847,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,2031103,524287,131071,16381,607,223] 4386847 → False := by
  apply chunk_sound C 7 [16777183,16248823] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n427 C
  · exact n429 C

private theorem n431 {P} (C : Data 137089 P) : State P [16777183,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4194271,2031103,16381,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n432 {P} (C : Data 137089 P) : State P [16777183,16248823,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248823,4194271,16381,607,223] 16777183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n433 {P} (C : Data 137089 P) : State P [16248823,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248823,4194271,524287,16381,607,223] 16248823 → False := by
  apply chunk_sound C 5 [16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n432 C

private theorem n434 {P} (C : Data 137089 P) : State P [33554167,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,4386847,2031103,524287,16381,607,223] 33554167 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n435 {P} (C : Data 137089 P) : State P [19886533,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,4386847,4194271,2031103,524287,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n436 {P} (C : Data 137089 P) : State P [33548287,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,4386847,4194271,2031103,524287,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n437 {P} (C : Data 137089 P) : State P [33554167,16777183,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16777183,4386847,2031103,16381,607,223] 33554167 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n438 {P} (C : Data 137089 P) : State P [19886533,16777183,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,16777183,4386847,4194271,2031103,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n439 {P} (C : Data 137089 P) : State P [33548287,16777183,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16777183,4386847,4194271,2031103,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n440 {P} (C : Data 137089 P) : State P [16777183,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,4386847,4194271,2031103,16381,607,223] 16777183 → False := by
  apply chunk_sound C 5 [33554167,19886533,33548287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n437 C
  · exact n438 C
  · exact n439 C

private theorem n441 {P} (C : Data 137089 P) : State P [33554167,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16248823,4386847,524287,16381,607,223] 33554167 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n442 {P} (C : Data 137089 P) : State P [19886533,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,16248823,4386847,4194271,524287,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n443 {P} (C : Data 137089 P) : State P [33548287,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16248823,4386847,4194271,524287,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n444 {P} (C : Data 137089 P) : State P [33554167,16777183,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,16777183,16248823,4386847,16381,607,223] 33554167 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n445 {P} (C : Data 137089 P) : State P [19886533,16777183,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,16777183,16248823,4386847,4194271,223] 19886533 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n446 {P} (C : Data 137089 P) : State P [33548287,16777183,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,16777183,16248823,4386847,4194271,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n447 {P} (C : Data 137089 P) : State P [16777183,16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16777183,16248823,4386847,4194271,16381,607,223] 16777183 → False := by
  apply chunk_sound C 6 [33554167,19886533,33548287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n444 C
  · exact n445 C
  · exact n446 C

private theorem n448 {P} (C : Data 137089 P) : State P [16248823,4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [16248823,4386847,4194271,524287,16381,607,223] 16248823 → False := by
  apply chunk_sound C 7 [33554167,19886533,33548287,16777183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n441 C
  · exact n442 C
  · exact n443 C
  · exact n447 C

private theorem n449 {P} (C : Data 137089 P) : State P [4386847,4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,2031103,524287,16381,607,223] 4386847 → False := by
  apply chunk_sound C 8 [33554167,19886533,33548287,16777183,16248823] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n434 C
  · exact n435 C
  · exact n436 C
  · exact n440 C
  · exact n448 C

private theorem n450 {P} (C : Data 137089 P) : State P [4194271,2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4194271,2031103,524287,16381,607,223] 4194271 → False := by
  apply chunk_sound C 9 [16777183,16248823,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n431 C
  · exact n433 C
  · exact n449 C

private theorem n451 {P} (C : Data 137089 P) : State P [2031103,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2031103,524287,131071,16381,607,223] 2031103 → False := by
  apply chunk_sound C 10 [16777183,16248823,4386847,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n424 C
  · exact n426 C
  · exact n430 C
  · exact n450 C

private theorem n452 {P} (C : Data 137089 P) : State P [67108351,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,1048573,16381,3967,607,223] 67108351 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n453 {P} (C : Data 137089 P) : State P [19886533,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,1048573,131071,3967,223] 19886533 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n454 {P} (C : Data 137089 P) : State P [33548287,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,1048573,131071,3967,607,223] 33548287 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n455 {P} (C : Data 137089 P) : State P [17326207,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [17326207,4386847,1048573,131071,16381,3967] 17326207 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n456 {P} (C : Data 137089 P) : State P [61141693,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [61141693,4386847,1048573,131071,16381,3967,607] 61141693 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n457 {P} (C : Data 137089 P) : State P [67108351,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,4386847,1048573,16381,3967,607,223] 67108351 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n458 {P} (C : Data 137089 P) : State P [67108351,19886533,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,19886533,4386847,1048573,3967,223] 67108351 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n459 {P} (C : Data 137089 P) : State P [19886533,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,4386847,1048573,131071,3967,223] 19886533 → False := by
  apply chunk_sound C 5 [67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n458 C

private theorem n460 {P} (C : Data 137089 P) : State P [77055007,33548287,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [77055007,33548287,4386847,1048573,131071,223] 77055007 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n461 {P} (C : Data 137089 P) : State P [61141693,33548287,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [61141693,33548287,4386847,1048573,131071,3967,607] 61141693 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n462 {P} (C : Data 137089 P) : State P [77055007,67108351,33548287,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [77055007,67108351,33548287,4386847,1048573,223] 77055007 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n463 {P} (C : Data 137089 P) : State P [67108351,33548287,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,33548287,4386847,1048573,3967,607,223] 67108351 → False := by
  apply chunk_sound C 5 [77055007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n462 C

private theorem n464 {P} (C : Data 137089 P) : State P [33548287,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,4386847,1048573,131071,3967,607,223] 33548287 → False := by
  apply chunk_sound C 6 [77055007,61141693,67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n460 C
  · exact n461 C
  · exact n463 C

private theorem n465 {P} (C : Data 137089 P) : State P [19886533,7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,7077127,4386847,1048573,131071] 19886533 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n466 {P} (C : Data 137089 P) : State P [67108351,33548287,7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,33548287,7077127,4386847,1048573,607] 67108351 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n467 {P} (C : Data 137089 P) : State P [33548287,7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,7077127,4386847,1048573,131071,607] 33548287 → False := by
  apply chunk_sound C 7 [67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n466 C

private theorem n468 {P} (C : Data 137089 P) : State P [140379103,67108351,7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [140379103,67108351,7077127,1048573,16381,607] 140379103 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n469 {P} (C : Data 137089 P) : State P [67108351,7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [67108351,7077127,4386847,1048573,16381,607] 67108351 → False := by
  apply chunk_sound C 6 [140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n468 C

private theorem n470 {P} (C : Data 137089 P) : State P [7077127,4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [7077127,4386847,1048573,131071,16381,607] 7077127 → False := by
  apply chunk_sound C 8 [19886533,33548287,67108351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n465 C
  · exact n467 C
  · exact n469 C

private theorem n471 {P} (C : Data 137089 P) : State P [4386847,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,1048573,131071,16381,3967,607,223] 4386847 → False := by
  apply chunk_sound C 9 [17326207,61141693,67108351,19886533,33548287,7077127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n455 C
  · exact n456 C
  · exact n457 C
  · exact n459 C
  · exact n464 C
  · exact n470 C

private theorem n472 {P} (C : Data 137089 P) : State P [19886533,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,4194271,1048573,3967,223] 19886533 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n473 {P} (C : Data 137089 P) : State P [33554167,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,1048573,16381,3967,607,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n474 {P} (C : Data 137089 P) : State P [33554167,33548287,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,33548287,1048573,3967,607,223] 33554167 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n475 {P} (C : Data 137089 P) : State P [33548287,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,4194271,1048573,3967,607,223] 33548287 → False := by
  apply chunk_sound C 5 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n474 C

private theorem n476 {P} (C : Data 137089 P) : State P [33548287,7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33548287,7077127,4194271,1048573,607] 33548287 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n477 {P} (C : Data 137089 P) : State P [561516541,280758271,33554167,19886533,7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,33554167,19886533,7077127,1048573] 561516541 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n478 {P} (C : Data 137089 P) : State P [280758271,33554167,19886533,7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,33554167,19886533,7077127,1048573] 280758271 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n477 C

private theorem n479 {P} (C : Data 137089 P) : State P [33554167,19886533,7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [33554167,19886533,7077127,1048573] 33554167 → False := by
  apply chunk_sound C 7 [280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n478 C

private theorem n480 {P} (C : Data 137089 P) : State P [19886533,7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [19886533,7077127,4194271,1048573] 19886533 → False := by
  apply chunk_sound C 8 [33554167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n479 C

private theorem n481 {P} (C : Data 137089 P) : State P [7077127,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [7077127,4194271,1048573,16381,607] 7077127 → False := by
  apply chunk_sound C 9 [33548287,19886533] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n476 C
  · exact n480 C

private theorem n482 {P} (C : Data 137089 P) : State P [452936191,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,4386847,4194271,1048573,16381,607] 452936191 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n483 {P} (C : Data 137089 P) : State P [519962623,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,4386847,4194271,1048573,16381,607,223] 519962623 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n484 {P} (C : Data 137089 P) : State P [519962623,467579263,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,467579263,4386847,4194271,1048573,607] 519962623 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n485 {P} (C : Data 137089 P) : State P [467579263,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,4386847,4194271,1048573,3967,607] 467579263 → False := by
  apply chunk_sound C 6 [519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n484 C

private theorem n486 {P} (C : Data 137089 P) : State P [2147477503,519962623,318184543,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,318184543,4386847,4194271,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n487 {P} (C : Data 137089 P) : State P [519962623,318184543,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,4386847,4194271,1048573,223] 519962623 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n486 C

private theorem n488 {P} (C : Data 137089 P) : State P [318184543,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,4386847,4194271,1048573,3967,223] 318184543 → False := by
  apply chunk_sound C 6 [519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n487 C

private theorem n489 {P} (C : Data 137089 P) : State P [140379103,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [140379103,77055007,4194271,1048573,16381,223] 140379103 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n490 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,77055007,4386847,4194271,16381,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n491 {P} (C : Data 137089 P) : State P [561516541,280758271,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,77055007,4386847,4194271,1048573,16381,223] 561516541 → False := by
  apply chunk_sound C 4 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n490 C

private theorem n492 {P} (C : Data 137089 P) : State P [561516541,467579263,280758271,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,467579263,77055007,4386847,4194271,1048573] 561516541 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n493 {P} (C : Data 137089 P) : State P [467579263,280758271,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,280758271,77055007,4386847,4194271,1048573] 467579263 → False := by
  apply chunk_sound C 5 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n492 C

private theorem n494 {P} (C : Data 137089 P) : State P [280758271,77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,77055007,4386847,4194271,1048573,16381,223] 280758271 → False := by
  apply chunk_sound C 6 [561516541,467579263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n491 C
  · exact n493 C

private theorem n495 {P} (C : Data 137089 P) : State P [77055007,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [77055007,4386847,4194271,1048573,16381,223] 77055007 → False := by
  apply chunk_sound C 7 [140379103,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n489 C
  · exact n494 C

private theorem n496 {P} (C : Data 137089 P) : State P [2147477503,519962623,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,69304831,4386847,4194271,16381] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n497 {P} (C : Data 137089 P) : State P [519962623,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,69304831,4386847,4194271,1048573,16381] 519962623 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n496 C

private theorem n498 {P} (C : Data 137089 P) : State P [2147477503,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,69304831,4386847,4194271,16381,3967] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n499 {P} (C : Data 137089 P) : State P [2147477503,519962623,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,280758271,69304831,4386847,4194271,16381] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n500 {P} (C : Data 137089 P) : State P [2147483647,519962623,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,519962623,280758271,69304831,4386847,4194271,1048573,16381] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n501 {P} (C : Data 137089 P) : State P [8871018367,4159700983,519962623,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8871018367,4159700983,280758271,4386847,4194271,1048573,16381] 8871018367 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n502 {P} (C : Data 137089 P) : State P [4159700983,519962623,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,280758271,69304831,4386847,4194271,1048573,16381] 4159700983 → False := by
  apply chunk_sound C 5 [8871018367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n501 C

private theorem n503 {P} (C : Data 137089 P) : State P [519962623,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,280758271,69304831,4386847,4194271,1048573,16381] 519962623 → False := by
  apply chunk_sound C 6 [2147477503,2147483647,4159700983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n499 C
  · exact n500 C
  · exact n502 C

private theorem n504 {P} (C : Data 137089 P) : State P [8871018367,4492132327,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8871018367,4492132327,4386847,4194271,1048573,16381,3967] 8871018367 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n505 {P} (C : Data 137089 P) : State P [4492132327,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,69304831,4386847,4194271,1048573,16381,3967] 4492132327 → False := by
  apply chunk_sound C 4 [8871018367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n504 C

private theorem n506 {P} (C : Data 137089 P) : State P [69610504063,8871018367,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,8871018367,2147477503,561516541,4386847,4194271,16381] 69610504063 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n507 {P} (C : Data 137089 P) : State P [8871018367,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8871018367,2147477503,561516541,4386847,4194271,16381,3967] 8871018367 → False := by
  apply chunk_sound C 4 [69610504063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n506 C

private theorem n508 {P} (C : Data 137089 P) : State P [532344233983,4492132327,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [532344233983,4492132327,2147477503,69304831,4386847,4194271] 532344233983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n509 {P} (C : Data 137089 P) : State P [2270564873221,4492132327,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2270564873221,4492132327,2147477503,4386847,4194271,3967] 2270564873221 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n510 {P} (C : Data 137089 P) : State P [4599943528447,4492132327,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4599943528447,4492132327,2147477503,69304831,4386847,4194271,16381,3967] 4599943528447 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n511 {P} (C : Data 137089 P) : State P [4492132327,2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147477503,69304831,4386847,4194271,16381,3967] 4492132327 → False := by
  apply chunk_sound C 5 [532344233983,2270564873221,4599943528447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n508 C
  · exact n509 C
  · exact n510 C

private theorem n512 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,69304831,4386847,4194271,16381,3967] 2147477503 → False := by
  apply chunk_sound C 6 [8871018367,4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n507 C
  · exact n511 C

private theorem n513 {P} (C : Data 137089 P) : State P [137437872127,8871018367,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,8871018367,2147483647,561516541,4386847,1048573,16381,3967] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n514 {P} (C : Data 137089 P) : State P [69610504063,8871018367,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,8871018367,2147483647,561516541,4386847,4194271,1048573,16381] 69610504063 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n515 {P} (C : Data 137089 P) : State P [8871018367,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8871018367,2147483647,561516541,4386847,4194271,1048573,16381,3967] 8871018367 → False := by
  apply chunk_sound C 4 [137437872127,69610504063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n513 C
  · exact n514 C

private theorem n516 {P} (C : Data 137089 P) : State P [8796067856383,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8796067856383,4492132327,2147483647,69304831,4386847,4194271,16381,3967] 8796067856383 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n517 {P} (C : Data 137089 P) : State P [8519000605183,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8519000605183,4492132327,2147483647,69304831,4386847,1048573,16381] 8519000605183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n518 {P} (C : Data 137089 P) : State P [532344233983,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [532344233983,4492132327,2147483647,69304831,4386847,4194271,1048573] 532344233983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n519 {P} (C : Data 137089 P) : State P [4541129746441,2270564873221,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4541129746441,4492132327,2147483647,4386847,4194271,1048573,3967] 4541129746441 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n520 {P} (C : Data 137089 P) : State P [2270564873221,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2270564873221,4492132327,2147483647,4386847,4194271,1048573,3967] 2270564873221 → False := by
  apply chunk_sound C 5 [4541129746441] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n519 C

private theorem n521 {P} (C : Data 137089 P) : State P [8796067856383,4599943528447,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8796067856383,4599943528447,4492132327,2147483647,69304831,4386847,4194271,16381,3967] 8796067856383 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n522 {P} (C : Data 137089 P) : State P [8519000605183,4599943528447,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8519000605183,4599943528447,4492132327,2147483647,69304831,4386847,1048573,16381] 8519000605183 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n523 {P} (C : Data 137089 P) : State P [4599943528447,4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4599943528447,4492132327,2147483647,69304831,4386847,4194271,1048573,16381,3967] 4599943528447 → False := by
  apply chunk_sound C 5 [8796067856383,8519000605183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n521 C
  · exact n522 C

private theorem n524 {P} (C : Data 137089 P) : State P [4492132327,2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,69304831,4386847,4194271,1048573,16381,3967] 4492132327 → False := by
  apply chunk_sound C 6 [8796067856383,8519000605183,532344233983,2270564873221,4599943528447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n516 C
  · exact n517 C
  · exact n518 C
  · exact n520 C
  · exact n523 C

private theorem n525 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,69304831,4386847,4194271,1048573,16381,3967] 2147483647 → False := by
  apply chunk_sound C 7 [8871018367,4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n515 C
  · exact n524 C

private theorem n526 {P} (C : Data 137089 P) : State P [561516541,280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,69304831,4386847,4194271,1048573,16381,3967] 561516541 → False := by
  apply chunk_sound C 8 [4492132327,2147477503,2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n505 C
  · exact n512 C
  · exact n525 C

private theorem n527 {P} (C : Data 137089 P) : State P [280758271,69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,69304831,4386847,4194271,1048573,16381,3967] 280758271 → False := by
  apply chunk_sound C 9 [2147477503,519962623,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n498 C
  · exact n503 C
  · exact n526 C

private theorem n528 {P} (C : Data 137089 P) : State P [69304831,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69304831,4386847,4194271,1048573,16381,3967] 69304831 → False := by
  apply chunk_sound C 10 [519962623,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n497 C
  · exact n527 C

private theorem n529 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,4386847,4194271,16381,3967,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n530 {P} (C : Data 137089 P) : State P [1272971263,561516541,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,4386847,4194271,1048573,16381,3967,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n531 {P} (C : Data 137089 P) : State P [561516541,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,4386847,4194271,1048573,16381,3967,607,223] 561516541 → False := by
  apply chunk_sound C 5 [2147477503,1272971263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n529 C
  · exact n530 C

private theorem n532 {P} (C : Data 137089 P) : State P [1272971263,561516541,452936191,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,452936191,4386847,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n533 {P} (C : Data 137089 P) : State P [2147477503,561516541,452936191,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,452936191,4386847,4194271,16381,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n534 {P} (C : Data 137089 P) : State P [561516541,452936191,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,452936191,4386847,4194271,1048573,16381,607] 561516541 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n532 C
  · exact n533 C

private theorem n535 {P} (C : Data 137089 P) : State P [452936191,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,280758271,4386847,4194271,1048573,16381,607] 452936191 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n534 C

private theorem n536 {P} (C : Data 137089 P) : State P [1272971263,561516541,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,467579263,4386847,4194271,1048573,3967] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n537 {P} (C : Data 137089 P) : State P [2147477503,561516541,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,467579263,4386847,4194271,3967,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n538 {P} (C : Data 137089 P) : State P [561516541,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,467579263,4386847,4194271,1048573,3967,607] 561516541 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n536 C
  · exact n537 C

private theorem n539 {P} (C : Data 137089 P) : State P [2147477503,519962623,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,467579263,280758271,4386847,4194271,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n540 {P} (C : Data 137089 P) : State P [1272971263,561516541,519962623,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,519962623,467579263,4386847,4194271,1048573] 1272971263 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n541 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,467579263,4386847,4194271,607] 2147477503 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n542 {P} (C : Data 137089 P) : State P [561516541,519962623,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,467579263,4386847,4194271,1048573,607] 561516541 → False := by
  apply chunk_sound C 6 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n540 C
  · exact n541 C

private theorem n543 {P} (C : Data 137089 P) : State P [519962623,467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,467579263,280758271,4386847,4194271,1048573,607] 519962623 → False := by
  apply chunk_sound C 7 [2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n539 C
  · exact n542 C

private theorem n544 {P} (C : Data 137089 P) : State P [467579263,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,280758271,4386847,4194271,1048573,3967,607] 467579263 → False := by
  apply chunk_sound C 8 [561516541,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n538 C
  · exact n543 C

private theorem n545 {P} (C : Data 137089 P) : State P [561516541,452936191,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,452936191,318184543,4386847,4194271,1048573] 561516541 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n546 {P} (C : Data 137089 P) : State P [452936191,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,318184543,280758271,4386847,4194271,1048573] 452936191 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n545 C

private theorem n547 {P} (C : Data 137089 P) : State P [2147477503,561516541,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,318184543,4386847,4194271,3967,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n548 {P} (C : Data 137089 P) : State P [561516541,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,318184543,4386847,4194271,1048573,3967,223] 561516541 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n547 C

private theorem n549 {P} (C : Data 137089 P) : State P [2147477503,519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,318184543,280758271,4386847,4194271,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n550 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,318184543,4386847,4194271,1048573,223] 2147483647 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n551 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,318184543,4386847,4194271,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n552 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,318184543,4386847,4194271,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n551 C

private theorem n553 {P} (C : Data 137089 P) : State P [561516541,519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,318184543,4386847,4194271,1048573,223] 561516541 → False := by
  apply chunk_sound C 6 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n550 C
  · exact n552 C

private theorem n554 {P} (C : Data 137089 P) : State P [519962623,318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,280758271,4386847,4194271,1048573,223] 519962623 → False := by
  apply chunk_sound C 7 [2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n549 C
  · exact n553 C

private theorem n555 {P} (C : Data 137089 P) : State P [318184543,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,280758271,4386847,4194271,1048573,3967,223] 318184543 → False := by
  apply chunk_sound C 8 [452936191,561516541,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n546 C
  · exact n548 C
  · exact n554 C

private theorem n556 {P} (C : Data 137089 P) : State P [1272971263,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,280758271,4386847,4194271,1048573,16381,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n557 {P} (C : Data 137089 P) : State P [2147477503,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,280758271,4386847,4194271,16381,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n558 {P} (C : Data 137089 P) : State P [4159700983,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,561516541,4386847,4194271,1048573,16381,607,223] 4159700983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n559 {P} (C : Data 137089 P) : State P [4159700983,2147483647,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,2147483647,561516541,4386847,4194271,1048573,16381,607,223] 4159700983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n560 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,4386847,4194271,1048573,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 4 [4159700983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n559 C

private theorem n561 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,519962623,4386847,4194271,16381,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n562 {P} (C : Data 137089 P) : State P [1272971263,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,519962623,4386847,4194271,1048573,16381,223] 1272971263 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n561 C

private theorem n563 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,4386847,4194271,16381,607,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n564 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,4386847,4194271,16381,607,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n563 C

private theorem n565 {P} (C : Data 137089 P) : State P [561516541,519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,4386847,4194271,1048573,16381,607,223] 561516541 → False := by
  apply chunk_sound C 6 [4159700983,2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n558 C
  · exact n560 C
  · exact n562 C
  · exact n564 C

private theorem n566 {P} (C : Data 137089 P) : State P [519962623,280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,280758271,4386847,4194271,1048573,16381,607,223] 519962623 → False := by
  apply chunk_sound C 7 [1272971263,2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n556 C
  · exact n557 C
  · exact n565 C

private theorem n567 {P} (C : Data 137089 P) : State P [280758271,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,4386847,4194271,1048573,16381,3967,607,223] 280758271 → False := by
  apply chunk_sound C 9 [561516541,452936191,467579263,318184543,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n531 C
  · exact n535 C
  · exact n544 C
  · exact n555 C
  · exact n566 C

private theorem n568 {P} (C : Data 137089 P) : State P [2147477503,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,61141693,4386847,4194271,16381,3967,607] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n569 {P} (C : Data 137089 P) : State P [2147483647,318184543,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,318184543,61141693,4386847,4194271,1048573,3967] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n570 {P} (C : Data 137089 P) : State P [2147483647,2147477503,318184543,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,318184543,61141693,4386847,4194271,3967] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n571 {P} (C : Data 137089 P) : State P [2147477503,318184543,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,318184543,61141693,4386847,4194271,3967] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n570 C

private theorem n572 {P} (C : Data 137089 P) : State P [318184543,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,61141693,4386847,4194271,1048573,3967] 318184543 → False := by
  apply chunk_sound C 6 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n569 C
  · exact n571 C

private theorem n573 {P} (C : Data 137089 P) : State P [2147483647,519962623,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,519962623,61141693,4386847,4194271,1048573,16381,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n574 {P} (C : Data 137089 P) : State P [1272971263,519962623,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,61141693,4386847,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n575 {P} (C : Data 137089 P) : State P [2147483647,2147477503,519962623,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,519962623,61141693,4386847,4194271,16381,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n576 {P} (C : Data 137089 P) : State P [2147477503,519962623,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,61141693,4386847,4194271,16381,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n575 C

private theorem n577 {P} (C : Data 137089 P) : State P [519962623,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,61141693,4386847,4194271,1048573,16381,607] 519962623 → False := by
  apply chunk_sound C 6 [2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n573 C
  · exact n574 C
  · exact n576 C

private theorem n578 {P} (C : Data 137089 P) : State P [5090952703,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5090952703,280758271,61141693,4386847,4194271,1048573,3967] 5090952703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n579 {P} (C : Data 137089 P) : State P [35937058687,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,61141693,4386847,4194271,1048573,16381,3967,607] 35937058687 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n580 {P} (C : Data 137089 P) : State P [35937058687,5091844993,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,5091844993,61141693,4386847,1048573,16381,3967] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n581 {P} (C : Data 137089 P) : State P [5091844993,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5091844993,280758271,61141693,4386847,1048573,16381,3967] 5091844993 → False := by
  apply chunk_sound C 4 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n580 C

private theorem n582 {P} (C : Data 137089 P) : State P [35937058687,20367540223,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,20367540223,61141693,4386847,4194271,1048573,16381,3967] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n583 {P} (C : Data 137089 P) : State P [20367540223,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [20367540223,280758271,61141693,4386847,4194271,1048573,16381,3967] 20367540223 → False := by
  apply chunk_sound C 4 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n582 C

private theorem n584 {P} (C : Data 137089 P) : State P [137437872127,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,2147477503,280758271,61141693,4386847,16381,3967,607] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n585 {P} (C : Data 137089 P) : State P [69610504063,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,2147477503,280758271,61141693,4386847,4194271,16381,607] 69610504063 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n586 {P} (C : Data 137089 P) : State P [81455243263,35937058687,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,35937058687,2147477503,61141693,4386847,4194271,3967] 81455243263 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n587 {P} (C : Data 137089 P) : State P [137437872127,35937058687,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,35937058687,2147477503,61141693,4386847,16381,3967,607] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n588 {P} (C : Data 137089 P) : State P [69610504063,35937058687,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,35937058687,2147477503,61141693,4386847,4194271,16381,607] 69610504063 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n589 {P} (C : Data 137089 P) : State P [35937058687,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,2147477503,61141693,4386847,4194271,16381,3967,607] 35937058687 → False := by
  apply chunk_sound C 6 [81455243263,137437872127,69610504063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n586 C
  · exact n587 C
  · exact n588 C

private theorem n590 {P} (C : Data 137089 P) : State P [69610504063,20367540223,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,20367540223,2147477503,280758271,61141693,4386847,4194271,16381] 69610504063 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n591 {P} (C : Data 137089 P) : State P [4599943528447,35937058687,20367540223,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4599943528447,35937058687,20367540223,2147477503,61141693,4386847,4194271,16381,3967] 4599943528447 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n592 {P} (C : Data 137089 P) : State P [35937058687,20367540223,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,20367540223,2147477503,61141693,4386847,4194271,16381,3967] 35937058687 → False := by
  apply chunk_sound C 4 [4599943528447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n591 C

private theorem n593 {P} (C : Data 137089 P) : State P [20367540223,2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [20367540223,2147477503,280758271,61141693,4386847,4194271,16381,3967] 20367540223 → False := by
  apply chunk_sound C 6 [69610504063,35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n590 C
  · exact n592 C

private theorem n594 {P} (C : Data 137089 P) : State P [2147477503,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,61141693,4386847,4194271,16381,3967,607] 2147477503 → False := by
  apply chunk_sound C 7 [137437872127,69610504063,35937058687,20367540223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n584 C
  · exact n585 C
  · exact n589 C
  · exact n593 C

private theorem n595 {P} (C : Data 137089 P) : State P [133110050911,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [133110050911,2147483647,280758271,61141693,4386847,4194271,16381,607] 133110050911 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n596 {P} (C : Data 137089 P) : State P [137437872127,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,2147483647,280758271,61141693,4386847,1048573,16381,3967,607] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n597 {P} (C : Data 137089 P) : State P [81455243263,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,2147483647,280758271,61141693,4386847,4194271,1048573,3967] 81455243263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n598 {P} (C : Data 137089 P) : State P [69610504063,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,2147483647,280758271,61141693,4386847,4194271,1048573,16381,607] 69610504063 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n599 {P} (C : Data 137089 P) : State P [137437872127,35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,35937058687,2147483647,61141693,4386847,1048573,16381,3967,607] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n600 {P} (C : Data 137089 P) : State P [133110050911,35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [133110050911,35937058687,2147483647,61141693,4386847,4194271,16381,607] 133110050911 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n601 {P} (C : Data 137089 P) : State P [81455243263,35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,35937058687,2147483647,61141693,4386847,4194271,1048573,3967] 81455243263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n602 {P} (C : Data 137089 P) : State P [81455243263,69610504063,35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [81455243263,69610504063,35937058687,2147483647,61141693,4386847,4194271,1048573] 81455243263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n603 {P} (C : Data 137089 P) : State P [69610504063,35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,35937058687,2147483647,61141693,4386847,4194271,1048573,16381,607] 69610504063 → False := by
  apply chunk_sound C 5 [81455243263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n602 C

private theorem n604 {P} (C : Data 137089 P) : State P [35937058687,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,2147483647,61141693,4386847,4194271,1048573,16381,3967,607] 35937058687 → False := by
  apply chunk_sound C 6 [137437872127,133110050911,81455243263,69610504063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n599 C
  · exact n600 C
  · exact n601 C
  · exact n603 C

private theorem n605 {P} (C : Data 137089 P) : State P [137437872127,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,20367540223,2147483647,280758271,61141693,4386847,1048573,16381,3967] 137437872127 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n606 {P} (C : Data 137089 P) : State P [133110050911,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [133110050911,20367540223,2147483647,280758271,61141693,4386847,4194271,16381] 133110050911 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n607 {P} (C : Data 137089 P) : State P [2299971756031,137437872127,69610504063,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2299971756031,137437872127,69610504063,20367540223,2147483647,61141693,4386847,1048573,16381] 2299971756031 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n608 {P} (C : Data 137089 P) : State P [137437872127,69610504063,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [137437872127,69610504063,20367540223,2147483647,280758271,61141693,4386847,1048573,16381] 137437872127 → False := by
  apply chunk_sound C 5 [2299971756031] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n607 C

private theorem n609 {P} (C : Data 137089 P) : State P [69610504063,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,16381] 69610504063 → False := by
  apply chunk_sound C 6 [137437872127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n608 C

private theorem n610 {P} (C : Data 137089 P) : State P [8519000605183,35937058687,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8519000605183,35937058687,20367540223,2147483647,61141693,4386847,1048573,16381] 8519000605183 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n611 {P} (C : Data 137089 P) : State P [532344233983,35937058687,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [532344233983,35937058687,20367540223,2147483647,61141693,4386847,4194271,1048573] 532344233983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n612 {P} (C : Data 137089 P) : State P [8519000605183,4599943528447,35937058687,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [8519000605183,4599943528447,35937058687,20367540223,2147483647,61141693,4386847,1048573,16381] 8519000605183 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n613 {P} (C : Data 137089 P) : State P [4599943528447,35937058687,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4599943528447,35937058687,20367540223,2147483647,61141693,4386847,4194271,1048573,16381,3967] 4599943528447 → False := by
  apply chunk_sound C 4 [8519000605183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n612 C

private theorem n614 {P} (C : Data 137089 P) : State P [35937058687,20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,20367540223,2147483647,61141693,4386847,4194271,1048573,16381,3967] 35937058687 → False := by
  apply chunk_sound C 5 [8519000605183,532344233983,4599943528447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n610 C
  · exact n611 C
  · exact n613 C

private theorem n615 {P} (C : Data 137089 P) : State P [20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [20367540223,2147483647,280758271,61141693,4386847,4194271,1048573,16381,3967] 20367540223 → False := by
  apply chunk_sound C 7 [137437872127,133110050911,69610504063,35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n605 C
  · exact n606 C
  · exact n609 C
  · exact n614 C

private theorem n616 {P} (C : Data 137089 P) : State P [2147483647,280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,280758271,61141693,4386847,4194271,1048573,16381,3967,607] 2147483647 → False := by
  apply chunk_sound C 8 [133110050911,137437872127,81455243263,69610504063,35937058687,20367540223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n595 C
  · exact n596 C
  · exact n597 C
  · exact n598 C
  · exact n604 C
  · exact n615 C

private theorem n617 {P} (C : Data 137089 P) : State P [280758271,61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,61141693,4386847,4194271,1048573,16381,3967,607] 280758271 → False := by
  apply chunk_sound C 9 [5090952703,35937058687,5091844993,20367540223,2147477503,2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n578 C
  · exact n579 C
  · exact n581 C
  · exact n583 C
  · exact n594 C
  · exact n616 C

private theorem n618 {P} (C : Data 137089 P) : State P [61141693,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [61141693,4386847,4194271,1048573,16381,3967,607] 61141693 → False := by
  apply chunk_sound C 10 [2147477503,318184543,519962623,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n568 C
  · exact n572 C
  · exact n577 C
  · exact n617 C

private theorem n619 {P} (C : Data 137089 P) : State P [2147477503,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,116916223,4386847,4194271,16381,3967,607] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n620 {P} (C : Data 137089 P) : State P [519962623,318184543,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,116916223,4386847,4194271,1048573] 519962623 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n621 {P} (C : Data 137089 P) : State P [318184543,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,116916223,4386847,4194271,1048573,3967] 318184543 → False := by
  apply chunk_sound C 6 [519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n620 C

private theorem n622 {P} (C : Data 137089 P) : State P [1272971263,519962623,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,116916223,4386847,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n623 {P} (C : Data 137089 P) : State P [2147477503,519962623,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,116916223,4386847,4194271,16381,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n624 {P} (C : Data 137089 P) : State P [519962623,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,116916223,4386847,4194271,1048573,16381,607] 519962623 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n622 C
  · exact n623 C

private theorem n625 {P} (C : Data 137089 P) : State P [2147477503,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,116916223,4386847,4194271,16381,3967,607] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n626 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,116916223,4386847,4194271,1048573,16381,3967,607] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n627 {P} (C : Data 137089 P) : State P [1272971263,561516541,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,116916223,4386847,4194271,1048573,16381,3967] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n628 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,116916223,4386847,4194271,16381,3967,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n629 {P} (C : Data 137089 P) : State P [561516541,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,116916223,4386847,4194271,1048573,16381,3967,607] 561516541 → False := by
  apply chunk_sound C 5 [2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n626 C
  · exact n627 C
  · exact n628 C

private theorem n630 {P} (C : Data 137089 P) : State P [2147477503,561516541,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,318184543,116916223,4386847,4194271,3967] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n631 {P} (C : Data 137089 P) : State P [561516541,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,318184543,116916223,4386847,4194271,1048573,3967] 561516541 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n630 C

private theorem n632 {P} (C : Data 137089 P) : State P [2147477503,519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,318184543,280758271,116916223,4386847,4194271] 2147477503 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n633 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,318184543,116916223,4386847,4194271,1048573] 2147483647 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n634 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,318184543,116916223,4386847,4194271] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n635 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,318184543,116916223,4386847,4194271] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n634 C

private theorem n636 {P} (C : Data 137089 P) : State P [561516541,519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,318184543,116916223,4386847,4194271,1048573] 561516541 → False := by
  apply chunk_sound C 6 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n633 C
  · exact n635 C

private theorem n637 {P} (C : Data 137089 P) : State P [519962623,318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,280758271,116916223,4386847,4194271,1048573] 519962623 → False := by
  apply chunk_sound C 7 [2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n632 C
  · exact n636 C

private theorem n638 {P} (C : Data 137089 P) : State P [318184543,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,280758271,116916223,4386847,4194271,1048573,3967] 318184543 → False := by
  apply chunk_sound C 8 [561516541,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n631 C
  · exact n637 C

private theorem n639 {P} (C : Data 137089 P) : State P [1272971263,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,280758271,116916223,4386847,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n640 {P} (C : Data 137089 P) : State P [2147477503,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,280758271,116916223,4386847,4194271,16381,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n641 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,116916223,4386847,4194271,1048573,16381,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n642 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,519962623,116916223,4386847,4194271,16381] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n643 {P} (C : Data 137089 P) : State P [1272971263,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,519962623,116916223,4386847,4194271,1048573,16381] 1272971263 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n642 C

private theorem n644 {P} (C : Data 137089 P) : State P [4159700983,2147483647,2147477503,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,2147483647,2147477503,561516541,116916223,4386847,4194271,16381,607] 4159700983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n645 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,116916223,4386847,4194271,16381,607] 2147483647 → False := by
  apply chunk_sound C 4 [4159700983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n644 C

private theorem n646 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,116916223,4386847,4194271,16381,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n645 C

private theorem n647 {P} (C : Data 137089 P) : State P [561516541,519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,116916223,4386847,4194271,1048573,16381,607] 561516541 → False := by
  apply chunk_sound C 6 [2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n641 C
  · exact n643 C
  · exact n646 C

private theorem n648 {P} (C : Data 137089 P) : State P [519962623,280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,280758271,116916223,4386847,4194271,1048573,16381,607] 519962623 → False := by
  apply chunk_sound C 7 [1272971263,2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n639 C
  · exact n640 C
  · exact n647 C

private theorem n649 {P} (C : Data 137089 P) : State P [280758271,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,116916223,4386847,4194271,1048573,16381,3967,607] 280758271 → False := by
  apply chunk_sound C 9 [2147477503,561516541,318184543,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n625 C
  · exact n629 C
  · exact n638 C
  · exact n648 C

private theorem n650 {P} (C : Data 137089 P) : State P [2147477503,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,140379103,116916223,4194271,16381,3967,607] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n651 {P} (C : Data 137089 P) : State P [318184543,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,140379103,116916223,4194271,1048573,3967] 318184543 → False := by
  exact sound C 6 _ _ _ (by decide +kernel)

private theorem n652 {P} (C : Data 137089 P) : State P [1272971263,519962623,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,140379103,116916223,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n653 {P} (C : Data 137089 P) : State P [2147483647,519962623,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,519962623,140379103,116916223,4194271,1048573,16381,607] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n654 {P} (C : Data 137089 P) : State P [2147483647,2147477503,519962623,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,519962623,140379103,116916223,4194271,16381,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n655 {P} (C : Data 137089 P) : State P [2147477503,519962623,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,140379103,116916223,4194271,16381,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n654 C

private theorem n656 {P} (C : Data 137089 P) : State P [519962623,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,140379103,116916223,4194271,1048573,16381,607] 519962623 → False := by
  apply chunk_sound C 6 [1272971263,2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n652 C
  · exact n653 C
  · exact n655 C

private theorem n657 {P} (C : Data 137089 P) : State P [5091844993,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5091844993,280758271,140379103,116916223,1048573,16381,3967] 5091844993 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n658 {P} (C : Data 137089 P) : State P [35937058687,1272971263,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,1272971263,140379103,116916223,4194271,1048573,16381,3967] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n659 {P} (C : Data 137089 P) : State P [1272971263,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,280758271,140379103,116916223,4194271,1048573,16381,3967] 1272971263 → False := by
  apply chunk_sound C 4 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n658 C

private theorem n660 {P} (C : Data 137089 P) : State P [35937058687,2147483647,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,2147483647,140379103,116916223,4194271,1048573,16381,3967,607] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n661 {P} (C : Data 137089 P) : State P [5090952703,2147483647,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5090952703,2147483647,280758271,140379103,116916223,4194271,1048573,3967] 5090952703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n662 {P} (C : Data 137089 P) : State P [5091844993,2147483647,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5091844993,2147483647,280758271,140379103,116916223,1048573,16381,3967] 5091844993 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n663 {P} (C : Data 137089 P) : State P [2147483647,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,280758271,140379103,116916223,4194271,1048573,16381,3967,607] 2147483647 → False := by
  apply chunk_sound C 5 [35937058687,5090952703,5091844993] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n660 C
  · exact n661 C
  · exact n662 C

private theorem n664 {P} (C : Data 137089 P) : State P [35937058687,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,2147477503,140379103,116916223,4194271,16381,3967,607] 35937058687 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n665 {P} (C : Data 137089 P) : State P [5090952703,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5090952703,2147477503,280758271,140379103,116916223,4194271,3967] 5090952703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n666 {P} (C : Data 137089 P) : State P [5091844993,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5091844993,2147477503,280758271,140379103,116916223,16381,3967] 5091844993 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n667 {P} (C : Data 137089 P) : State P [69610504063,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,2147483647,2147477503,280758271,140379103,116916223,4194271,16381,607] 69610504063 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n668 {P} (C : Data 137089 P) : State P [20367540223,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [20367540223,2147483647,2147477503,280758271,140379103,116916223,4194271,16381,3967] 20367540223 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n669 {P} (C : Data 137089 P) : State P [5090952703,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5090952703,2147483647,2147477503,280758271,140379103,116916223,4194271,3967] 5090952703 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n670 {P} (C : Data 137089 P) : State P [69610504063,35937058687,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [69610504063,35937058687,2147483647,2147477503,140379103,116916223,4194271,16381,607] 69610504063 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n671 {P} (C : Data 137089 P) : State P [35937058687,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,2147483647,2147477503,140379103,116916223,4194271,16381,3967,607] 35937058687 → False := by
  apply chunk_sound C 4 [69610504063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n670 C

private theorem n672 {P} (C : Data 137089 P) : State P [40734759943,35937058687,5091844993,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [40734759943,35937058687,2147483647,2147477503,140379103,116916223,16381,3967] 40734759943 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n673 {P} (C : Data 137089 P) : State P [35937058687,5091844993,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [35937058687,5091844993,2147483647,2147477503,140379103,116916223,16381,3967] 35937058687 → False := by
  apply chunk_sound C 4 [40734759943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n672 C

private theorem n674 {P} (C : Data 137089 P) : State P [5091844993,2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [5091844993,2147483647,2147477503,280758271,140379103,116916223,16381,3967] 5091844993 → False := by
  apply chunk_sound C 5 [35937058687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n673 C

private theorem n675 {P} (C : Data 137089 P) : State P [2147483647,2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,280758271,140379103,116916223,4194271,16381,3967,607] 2147483647 → False := by
  apply chunk_sound C 6 [69610504063,20367540223,5090952703,35937058687,5091844993] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n667 C
  · exact n668 C
  · exact n669 C
  · exact n671 C
  · exact n674 C

private theorem n676 {P} (C : Data 137089 P) : State P [2147477503,280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,140379103,116916223,4194271,16381,3967,607] 2147477503 → False := by
  apply chunk_sound C 7 [35937058687,5090952703,5091844993,2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n664 C
  · exact n665 C
  · exact n666 C
  · exact n675 C

private theorem n677 {P} (C : Data 137089 P) : State P [280758271,140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,116916223,4194271,1048573,16381,3967,607] 280758271 → False := by
  apply chunk_sound C 8 [5091844993,1272971263,2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n657 C
  · exact n659 C
  · exact n663 C
  · exact n676 C

private theorem n678 {P} (C : Data 137089 P) : State P [140379103,116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [140379103,116916223,4194271,1048573,16381,3967,607] 140379103 → False := by
  apply chunk_sound C 9 [2147477503,318184543,519962623,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n650 C
  · exact n651 C
  · exact n656 C
  · exact n677 C

private theorem n679 {P} (C : Data 137089 P) : State P [116916223,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [116916223,4386847,4194271,1048573,16381,3967,607] 116916223 → False := by
  apply chunk_sound C 10 [2147477503,318184543,519962623,280758271,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n619 C
  · exact n621 C
  · exact n624 C
  · exact n649 C
  · exact n678 C

private theorem n680 {P} (C : Data 137089 P) : State P [2147477503,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,140379103,4194271,16381,3967,607,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n681 {P} (C : Data 137089 P) : State P [452936191,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,140379103,4194271,1048573,16381,607] 452936191 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n682 {P} (C : Data 137089 P) : State P [2147477503,519962623,467579263,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,467579263,140379103,4194271,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n683 {P} (C : Data 137089 P) : State P [519962623,467579263,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,467579263,140379103,4194271,1048573,607] 519962623 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n682 C

private theorem n684 {P} (C : Data 137089 P) : State P [467579263,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,140379103,4194271,1048573,3967,607] 467579263 → False := by
  apply chunk_sound C 6 [519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n683 C

private theorem n685 {P} (C : Data 137089 P) : State P [452936191,318184543,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,318184543,140379103,4194271,1048573] 452936191 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n686 {P} (C : Data 137089 P) : State P [2147477503,519962623,318184543,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,318184543,140379103,4194271,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n687 {P} (C : Data 137089 P) : State P [519962623,318184543,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,140379103,4194271,1048573,223] 519962623 → False := by
  apply chunk_sound C 5 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n686 C

private theorem n688 {P} (C : Data 137089 P) : State P [318184543,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,140379103,4194271,1048573,3967,223] 318184543 → False := by
  apply chunk_sound C 6 [452936191,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n685 C
  · exact n687 C

private theorem n689 {P} (C : Data 137089 P) : State P [1272971263,519962623,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,140379103,4194271,1048573,16381,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n690 {P} (C : Data 137089 P) : State P [2147477503,519962623,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,140379103,4194271,16381,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n691 {P} (C : Data 137089 P) : State P [519962623,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,140379103,4194271,1048573,16381,607,223] 519962623 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n689 C
  · exact n690 C

private theorem n692 {P} (C : Data 137089 P) : State P [1272971263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,280758271,140379103,4194271,1048573,16381,3967,223] 1272971263 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n693 {P} (C : Data 137089 P) : State P [2147477503,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,280758271,140379103,4194271,16381,3967,607,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n694 {P} (C : Data 137089 P) : State P [1272971263,561516541,452936191,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,452936191,140379103,4194271,1048573,16381] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n695 {P} (C : Data 137089 P) : State P [2147477503,561516541,452936191,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,452936191,140379103,4194271,16381,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n696 {P} (C : Data 137089 P) : State P [561516541,452936191,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,452936191,140379103,4194271,1048573,16381,607] 561516541 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n694 C
  · exact n695 C

private theorem n697 {P} (C : Data 137089 P) : State P [452936191,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,280758271,140379103,4194271,1048573,16381,607] 452936191 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n696 C

private theorem n698 {P} (C : Data 137089 P) : State P [4492132327,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,140379103,4194271,1048573,16381,3967,607,223] 4492132327 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n699 {P} (C : Data 137089 P) : State P [4492132327,2147483647,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4492132327,2147483647,140379103,4194271,1048573,16381,3967,607,223] 4492132327 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n700 {P} (C : Data 137089 P) : State P [2147483647,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,140379103,4194271,1048573,16381,3967,607,223] 2147483647 → False := by
  apply chunk_sound C 4 [4492132327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n699 C

private theorem n701 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,140379103,4194271,16381,3967,223] 2147477503 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n702 {P} (C : Data 137089 P) : State P [1272971263,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,140379103,4194271,1048573,16381,3967,223] 1272971263 → False := by
  apply chunk_sound C 4 [2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n701 C

private theorem n703 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,140379103,4194271,16381,3967,607,223] 2147483647 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n704 {P} (C : Data 137089 P) : State P [2147477503,561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,140379103,4194271,16381,3967,607,223] 2147477503 → False := by
  apply chunk_sound C 4 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n703 C

private theorem n705 {P} (C : Data 137089 P) : State P [561516541,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,140379103,4194271,1048573,16381,3967,607,223] 561516541 → False := by
  apply chunk_sound C 5 [4492132327,2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n698 C
  · exact n700 C
  · exact n702 C
  · exact n704 C

private theorem n706 {P} (C : Data 137089 P) : State P [1272971263,561516541,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,467579263,140379103,4194271,1048573,3967] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n707 {P} (C : Data 137089 P) : State P [2147477503,561516541,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,467579263,140379103,4194271,3967,607] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n708 {P} (C : Data 137089 P) : State P [561516541,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,467579263,140379103,4194271,1048573,3967,607] 561516541 → False := by
  apply chunk_sound C 5 [1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n706 C
  · exact n707 C

private theorem n709 {P} (C : Data 137089 P) : State P [1272971263,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,467579263,280758271,140379103,4194271,1048573] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n710 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,467579263,140379103,4194271,1048573,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n711 {P} (C : Data 137089 P) : State P [1272971263,561516541,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,519962623,467579263,140379103,4194271,1048573] 1272971263 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n712 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,467579263,140379103,4194271,607] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n713 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,467579263,140379103,4194271,607] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n712 C

private theorem n714 {P} (C : Data 137089 P) : State P [561516541,519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,467579263,140379103,4194271,1048573,607] 561516541 → False := by
  apply chunk_sound C 6 [2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n710 C
  · exact n711 C
  · exact n713 C

private theorem n715 {P} (C : Data 137089 P) : State P [519962623,467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,467579263,280758271,140379103,4194271,1048573,607] 519962623 → False := by
  apply chunk_sound C 7 [1272971263,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n709 C
  · exact n714 C

private theorem n716 {P} (C : Data 137089 P) : State P [467579263,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [467579263,280758271,140379103,4194271,1048573,3967,607] 467579263 → False := by
  apply chunk_sound C 8 [561516541,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n708 C
  · exact n715 C

private theorem n717 {P} (C : Data 137089 P) : State P [561516541,452936191,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,452936191,318184543,140379103,4194271,1048573] 561516541 → False := by
  exact sound C 5 _ _ _ (by decide +kernel)

private theorem n718 {P} (C : Data 137089 P) : State P [452936191,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [452936191,318184543,280758271,140379103,4194271,1048573] 452936191 → False := by
  apply chunk_sound C 6 [561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n717 C

private theorem n719 {P} (C : Data 137089 P) : State P [2147483647,561516541,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,318184543,140379103,4194271,1048573,3967,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n720 {P} (C : Data 137089 P) : State P [2147477503,561516541,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,318184543,140379103,4194271,3967,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n721 {P} (C : Data 137089 P) : State P [561516541,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,318184543,140379103,4194271,1048573,3967,223] 561516541 → False := by
  apply chunk_sound C 5 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n719 C
  · exact n720 C

private theorem n722 {P} (C : Data 137089 P) : State P [2147477503,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,318184543,280758271,140379103,4194271,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n723 {P} (C : Data 137089 P) : State P [2545476343,561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2545476343,561516541,519962623,140379103,4194271,1048573,223] 2545476343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n724 {P} (C : Data 137089 P) : State P [2545476343,2147483647,561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2545476343,2147483647,561516541,519962623,140379103,4194271,1048573,223] 2545476343 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n725 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,318184543,140379103,4194271,1048573,223] 2147483647 → False := by
  apply chunk_sound C 5 [2545476343] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n724 C

private theorem n726 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,318184543,140379103,4194271,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n727 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,318184543,140379103,4194271,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n726 C

private theorem n728 {P} (C : Data 137089 P) : State P [561516541,519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,318184543,140379103,4194271,1048573,223] 561516541 → False := by
  apply chunk_sound C 6 [2545476343,2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n723 C
  · exact n725 C
  · exact n727 C

private theorem n729 {P} (C : Data 137089 P) : State P [519962623,318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,318184543,280758271,140379103,4194271,1048573,223] 519962623 → False := by
  apply chunk_sound C 7 [2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n722 C
  · exact n728 C

private theorem n730 {P} (C : Data 137089 P) : State P [318184543,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [318184543,280758271,140379103,4194271,1048573,3967,223] 318184543 → False := by
  apply chunk_sound C 8 [452936191,561516541,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n718 C
  · exact n721 C
  · exact n729 C

private theorem n731 {P} (C : Data 137089 P) : State P [2147483647,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,519962623,280758271,140379103,4194271,1048573,16381,607,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n732 {P} (C : Data 137089 P) : State P [1272971263,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,519962623,280758271,140379103,4194271,1048573,16381,223] 1272971263 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n733 {P} (C : Data 137089 P) : State P [2147477503,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,519962623,280758271,140379103,4194271,16381,607,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n734 {P} (C : Data 137089 P) : State P [4159700983,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,561516541,140379103,4194271,1048573,16381,607,223] 4159700983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n735 {P} (C : Data 137089 P) : State P [4159700983,2147483647,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,2147483647,561516541,140379103,4194271,1048573,16381,607,223] 4159700983 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n736 {P} (C : Data 137089 P) : State P [2147483647,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,561516541,519962623,140379103,4194271,1048573,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 5 [4159700983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n735 C

private theorem n737 {P} (C : Data 137089 P) : State P [2147483647,1272971263,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,1272971263,561516541,519962623,140379103,4194271,1048573,16381,223] 2147483647 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n738 {P} (C : Data 137089 P) : State P [2147477503,1272971263,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,1272971263,561516541,519962623,140379103,4194271,16381,223] 2147477503 → False := by
  exact sound C 4 _ _ _ (by decide +kernel)

private theorem n739 {P} (C : Data 137089 P) : State P [1272971263,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1272971263,561516541,519962623,140379103,4194271,1048573,16381,223] 1272971263 → False := by
  apply chunk_sound C 5 [2147483647,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n737 C
  · exact n738 C

private theorem n740 {P} (C : Data 137089 P) : State P [4159700983,2147483647,2147477503,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4159700983,2147483647,2147477503,561516541,140379103,4194271,16381,607,223] 4159700983 → False := by
  exact sound C 3 _ _ _ (by decide +kernel)

private theorem n741 {P} (C : Data 137089 P) : State P [2147483647,2147477503,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147483647,2147477503,561516541,519962623,140379103,4194271,16381,607,223] 2147483647 → False := by
  apply chunk_sound C 4 [4159700983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n740 C

private theorem n742 {P} (C : Data 137089 P) : State P [2147477503,561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [2147477503,561516541,519962623,140379103,4194271,16381,607,223] 2147477503 → False := by
  apply chunk_sound C 5 [2147483647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n741 C

private theorem n743 {P} (C : Data 137089 P) : State P [561516541,519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [561516541,519962623,140379103,4194271,1048573,16381,607,223] 561516541 → False := by
  apply chunk_sound C 6 [4159700983,2147483647,1272971263,2147477503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n734 C
  · exact n736 C
  · exact n739 C
  · exact n742 C

private theorem n744 {P} (C : Data 137089 P) : State P [519962623,280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [519962623,280758271,140379103,4194271,1048573,16381,607,223] 519962623 → False := by
  apply chunk_sound C 7 [2147483647,1272971263,2147477503,561516541] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact n731 C
  · exact n732 C
  · exact n733 C
  · exact n743 C

private theorem n745 {P} (C : Data 137089 P) : State P [280758271,140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [280758271,140379103,4194271,1048573,16381,3967,607,223] 280758271 → False := by
  apply chunk_sound C 9 [1272971263,2147477503,452936191,561516541,467579263,318184543,519962623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n692 C
  · exact n693 C
  · exact n697 C
  · exact n705 C
  · exact n716 C
  · exact n730 C
  · exact n744 C

private theorem n746 {P} (C : Data 137089 P) : State P [140379103,4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [140379103,4194271,1048573,16381,3967,607,223] 140379103 → False := by
  apply chunk_sound C 10 [2147477503,452936191,467579263,318184543,519962623,280758271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n680 C
  · exact n681 C
  · exact n684 C
  · exact n688 C
  · exact n691 C
  · exact n745 C

private theorem n747 {P} (C : Data 137089 P) : State P [4386847,4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4386847,4194271,1048573,16381,3967,607,223] 4386847 → False := by
  apply chunk_sound C 11 [452936191,519962623,467579263,318184543,77055007,69304831,280758271,61141693,116916223,140379103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n482 C
  · exact n483 C
  · exact n485 C
  · exact n488 C
  · exact n495 C
  · exact n528 C
  · exact n567 C
  · exact n618 C
  · exact n679 C
  · exact n746 C

private theorem n748 {P} (C : Data 137089 P) : State P [4194271,1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [4194271,1048573,16381,3967,607,223] 4194271 → False := by
  apply chunk_sound C 12 [19886533,33554167,33548287,7077127,4386847] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n472 C
  · exact n473 C
  · exact n475 C
  · exact n481 C
  · exact n747 C

private theorem n749 {P} (C : Data 137089 P) : State P [1048573,524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [1048573,131071,16381,3967,607,223] 1048573 → False := by
  apply chunk_sound C 13 [67108351,19886533,33548287,4386847,4194271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n452 C
  · exact n453 C
  · exact n454 C
  · exact n471 C
  · exact n748 C

private theorem n750 {P} (C : Data 137089 P) : State P [524287,131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [524287,131071,16381,3967,607,223] 524287 → False := by
  apply chunk_sound C 14 [4386847,4194271,1769281,2031103,1048573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact n402 C
  · exact n408 C
  · exact n423 C
  · exact n451 C
  · exact n749 C

private theorem n751 {P} (C : Data 137089 P) : State P [131071,16381,8191,3967,607,3,5,7,19,31,223,274177] [131071,16381,3967,607,223] 131071 → False := by
  apply chunk_sound C 15 [1769281,2031103,524287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact n400 C
  · exact n401 C
  · exact n750 C

private theorem n752 {P} (C : Data 137089 P) : State P [16381,8191,3967,607,3,5,7,19,31,223,274177] [16381,3967,607,223] 16381 → False := by
  apply chunk_sound C 16 [126943,131071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n399 C
  · exact n751 C

private theorem n753 {P} (C : Data 137089 P) : State P [8191,3967,607,3,5,7,19,31,223,274177] [8191,3967,607,223] 8191 → False := by
  apply chunk_sound C 21 [19423,16381] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n301 C
  · exact n752 C

private theorem n754 {P} (C : Data 137089 P) : State P [3967,607,3,5,7,19,31,223,274177] [3967,607,223] 3967 → False := by
  apply chunk_sound C 22 [7933,8191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact n103 C
  · exact n753 C

private theorem n755 {P} (C : Data 137089 P) : State P [607,3,5,7,19,31,223,274177] [607,31,223] 607 → False := by
  apply chunk_sound C 23 [3967] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n754 C

private theorem n756 {P} (C : Data 137089 P) : State P [3,5,7,19,31,223,274177] [19,31,223] 1 → False := by
  apply chunk_sound C 24 [607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact n755 C
end Gap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2.H1 := by
  exact Gap.finish Gap.n79 Gap.n756
