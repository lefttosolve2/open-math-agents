import OMAStatements.S_mo_476077
import Mathlib

open OMA.S_mo_476077 Polynomial

private lemma finset_prod_one_add_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    ∀ k : ℕ, (∏ j ∈ s, (1 + C (w j) * X)).coeff k = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hempty : Finset.powersetCard (k + 1) (∅ : Finset ι) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
        rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
        exact Nat.succ_ne_zero k hcard.symm
      simp [coeff_one, hempty]
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    have hcoeff : ∀ (p : Polynomial ℝ) (m : ℕ),
        ((1 + C (w a) * X) * p).coeff m =
          p.coeff m + match m with | 0 => 0 | n + 1 => w a * p.coeff n := by
      intro p m
      rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
      cases m with
      | zero => simp
      | succ n => simp
    rw [hcoeff]
    cases k with
    | zero =>
      simp [ih 0]
    | succ k =>
      dsimp only
      rw [ih (k + 1), ih k, Finset.powersetCard_succ_insert ha]
      rw [Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha (Finset.mem_powersetCard.mp ht |>.1 h)
          rw [Finset.prod_insert hat]
        · intro t1 ht1 t2 ht2 heq
          have ha1 : a ∉ t1 := fun h => ha (Finset.mem_powersetCard.mp ht1 |>.1 h)
          have ha2 : a ∉ t2 := fun h => ha (Finset.mem_powersetCard.mp ht2 |>.1 h)
          have h1 := congrArg (fun u => u.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powersetCard.mp ht1 |>.1 (Finset.mem_insert_self a u))

private lemma e_scale {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : ℕ) :
    e (fun j => c * x j) k = c ^ k * e x k := by
  unfold e
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

private lemma e_zero {n : ℕ} (x : Fin n → ℝ) : e x 0 = 1 := by
  simp [e]

private noncomputable def msPoly (s : Multiset ℝ) : Polynomial ℝ :=
  (s.map (fun w => 1 + C w * X)).prod

private lemma msPoly_zero : msPoly 0 = 1 := by
  simp [msPoly]

private lemma msPoly_cons (w : ℝ) (s : Multiset ℝ) :
    msPoly (w ::ₘ s) = (1 + C w * X) * msPoly s := by
  simp [msPoly]

private lemma msPoly_coeff_identities (s : Multiset ℝ) :
    (msPoly s).coeff 0 = 1 ∧
    (msPoly s).coeff 1 = s.sum ∧
    ((msPoly s).coeff 1) ^ 2 - 2 * (msPoly s).coeff 2 = (s.map (fun w => w ^ 2)).sum ∧
    ((msPoly s).coeff 1) ^ 3 - 3 * (msPoly s).coeff 1 * (msPoly s).coeff 2 + 3 * (msPoly s).coeff 3 =
      (s.map (fun w => w ^ 3)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [msPoly_zero, coeff_one]
  | cons w s ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have hc : ∀ k, (msPoly (w ::ₘ s)).coeff k =
        (msPoly s).coeff k + match k with | 0 => 0 | m + 1 => w * (msPoly s).coeff m := by
      intro k
      rw [msPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp
    have c0 : (msPoly (w ::ₘ s)).coeff 0 = 1 := by simpa [h0] using hc 0
    have c1 : (msPoly (w ::ₘ s)).coeff 1 = (msPoly s).coeff 1 + w := by
      have := hc 1; simp [h0] at this; linarith
    have c2 : (msPoly (w ::ₘ s)).coeff 2 = (msPoly s).coeff 2 + w * (msPoly s).coeff 1 := by
      simpa using hc 2
    have c3 : (msPoly (w ::ₘ s)).coeff 3 = (msPoly s).coeff 3 + w * (msPoly s).coeff 2 := by
      simpa using hc 3
    refine ⟨c0, ?_, ?_, ?_⟩
    · rw [c1, h1, Multiset.sum_cons]; ring
    · rw [c1, c2, Multiset.map_cons, Multiset.sum_cons, ← h2]; ring
    · rw [c1, c2, c3, Multiset.map_cons, Multiset.sum_cons, ← h3]; ring

private lemma msPoly_ineq_p2 (s : Multiset ℝ) :
    0 ≤ ((msPoly s).coeff 1) ^ 2 - 2 * (msPoly s).coeff 2 := by
  rw [(msPoly_coeff_identities s).2.2.1]
  exact Multiset.sum_nonneg fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
    exact sq_nonneg w

private lemma msPoly_ineq_p2_sub_p3 (s : Multiset ℝ) (hs : ∀ w ∈ s, w ≤ 1) :
    0 ≤ (((msPoly s).coeff 1) ^ 2 - 2 * (msPoly s).coeff 2) -
        (((msPoly s).coeff 1) ^ 3 - 3 * (msPoly s).coeff 1 * (msPoly s).coeff 2 +
          3 * (msPoly s).coeff 3) := by
  have h := msPoly_coeff_identities s
  rw [h.2.2.1, h.2.2.2]
  have hsub : ∀ t : Multiset ℝ, (t.map (fun w => w ^ 2)).sum - (t.map (fun w => w ^ 3)).sum =
      (t.map (fun w => w ^ 2 * (1 - w))).sum := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      linarith
  rw [hsub s]
  exact Multiset.sum_nonneg fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
    have hw1 : w ≤ 1 := hs w hw
    exact mul_nonneg (sq_nonneg w) (by linarith)

private lemma msPoly_deriv_bound (s : Multiset ℝ) (hs : ∀ w ∈ s, w ≤ 1)
    {u : ℝ} (hu1 : -1 < u) (hu2 : u ≤ 0) :
    0 < (msPoly s).eval u ∧ s.sum * (msPoly s).eval u ≤ (derivative (msPoly s)).eval u := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [msPoly_zero]
  | cons w s ih =>
    have hw : w ≤ 1 := hs w (Multiset.mem_cons_self w s)
    have hst : ∀ x ∈ s, x ≤ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases ih hst with ⟨hBpos, hBderiv⟩
    have hApos : 0 < 1 + w * u := by nlinarith
    have heval : (msPoly (w ::ₘ s)).eval u = (1 + w * u) * (msPoly s).eval u := by
      simp [msPoly_cons]
    have hderiv : (derivative (msPoly (w ::ₘ s))).eval u =
        w * (msPoly s).eval u + (1 + w * u) * (derivative (msPoly s)).eval u := by
      rw [msPoly_cons, derivative_mul, derivative_add, derivative_one, zero_add,
        derivative_C_mul, derivative_X, mul_one]
      simp
    refine ⟨?_, ?_⟩
    · rw [heval]; exact mul_pos hApos hBpos
    · rw [heval, hderiv, Multiset.sum_cons]
      have h1 : (1 + w * u) * (s.sum * (msPoly s).eval u) ≤
          (1 + w * u) * (derivative (msPoly s)).eval u :=
        mul_le_mul_of_nonneg_left hBderiv (le_of_lt hApos)
      have h2 : 0 ≤ (-u) * w ^ 2 * (msPoly s).eval u :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg w)) (le_of_lt hBpos)
      nlinarith

private lemma splits_eq_eval_zero_mul_msPoly {Q : Polynomial ℝ}
    (hS : Q.Splits) (h0 : Q.eval 0 ≠ 0) :
    Q = C (Q.eval 0) * msPoly (Q.roots.map (fun r => -r⁻¹)) := by
  have hzero : (0 : ℝ) ∉ Q.roots := by
    intro hmem
    have hQne : Q ≠ 0 := by
      intro hQ; apply h0; simp [hQ]
    exact h0 ((mem_roots hQne).mp hmem)
  have hprod : (Q.roots.map (fun r => X - C r)).prod =
      C ((Q.roots.map (fun r => -r)).prod) * msPoly (Q.roots.map (fun r => -r⁻¹)) := by
    unfold msPoly
    rw [Multiset.map_map]
    have hfun : ∀ r ∈ Q.roots, X - C r = C (-r) * (1 + C (-r⁻¹) * X) := by
      intro r hr
      have hr0 : r ≠ 0 := fun h => hzero (h ▸ hr)
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, neg_mul_neg, mul_inv_cancel₀ hr0,
        map_one, one_mul, map_neg]
      ring
    have hmap : Q.roots.map (fun r => X - C r) =
        Q.roots.map (fun r => C (-r) * (1 + C (-r⁻¹) * X)) :=
      Multiset.map_congr rfl hfun
    rw [hmap, Multiset.prod_map_mul]
    congr 1
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  have hQeq : Q = C (Q.leadingCoeff * (Q.roots.map (fun r => -r)).prod) *
      msPoly (Q.roots.map (fun r => -r⁻¹)) := by
    calc Q = C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod := hS.eq_prod_roots
    _ = C Q.leadingCoeff * (C ((Q.roots.map (fun r => -r)).prod) *
          msPoly (Q.roots.map (fun r => -r⁻¹))) := by rw [hprod]
    _ = C (Q.leadingCoeff * (Q.roots.map (fun r => -r)).prod) *
          msPoly (Q.roots.map (fun r => -r⁻¹)) := by rw [← mul_assoc, ← map_mul]
  have hev0 : Q.eval 0 = Q.leadingCoeff * (Q.roots.map (fun r => -r)).prod := by
    have hms0 : (msPoly (Q.roots.map (fun r => -r⁻¹))).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, (msPoly_coeff_identities _).1]
    have := congrArg (eval 0) hQeq
    simpa [hms0] using this
  rwa [← hev0] at hQeq

private lemma invRoots_le_one {Q : Polynomial ℝ} (h0 : Q.eval 0 ≠ 0)
    (hno : ∀ r ∈ Q.roots, ¬ (-1 < r ∧ r ≤ 0)) :
    ∀ w ∈ Q.roots.map (fun r => -r⁻¹), w ≤ 1 := by
  intro w hw
  rcases Multiset.mem_map.mp hw with ⟨r, hr, rfl⟩
  have hQne : Q ≠ 0 := fun h => h0 (by simp [h])
  have hr0 : r ≠ 0 := fun h => h0 (by simpa [h] using (mem_roots hQne).mp hr)
  have hnot := hno r hr
  rcases lt_or_gt_of_ne hr0 with hlt | hgt
  · have hrle : r ≤ -1 := by
      by_contra h
      push Not at h
      exact hnot ⟨h, le_of_lt hlt⟩
    have hge1 : 1 ≤ -r := by linarith
    have : (-r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    simpa [inv_neg] using this
  · have : 0 < r⁻¹ := inv_pos.mpr hgt
    linarith

private lemma multiset_sum_count_le_card {α : Type*} [DecidableEq α]
    (m : Multiset α) (U : Finset α) :
    ∑ x ∈ U, Multiset.count x m ≤ m.card := by
  have h1 : ∑ x ∈ U, Multiset.count x m = ∑ x ∈ U ∩ m.toFinset, Multiset.count x m := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hxU hx
    have : x ∉ m := fun hm => hx (Finset.mem_inter.mpr ⟨hxU, Multiset.mem_toFinset.mpr hm⟩)
    exact Multiset.count_eq_zero.mpr this
  rw [h1]
  calc ∑ x ∈ U ∩ m.toFinset, Multiset.count x m
      ≤ ∑ x ∈ m.toFinset, Multiset.count x m :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = m.card := Multiset.toFinset_sum_count_eq m

private lemma splits_derivative {p : Polynomial ℝ} (hp : p.Splits) :
    (derivative p).Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · apply Splits.of_natDegree_le_one
    rw [natDegree_derivative]
    omega
  push Not at hdeg
  have hp0 : p ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hdp0 : derivative p ≠ 0 := by
    intro h
    have h1 : (derivative p).natDegree = 0 := by rw [h, natDegree_zero]
    rw [natDegree_derivative] at h1
    omega
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' (derivative p))
  rw [natDegree_derivative]
  let S : Finset ℝ := p.roots.toFinset
  have hScard_sum : ∑ r ∈ S, Multiset.count r p.roots = p.natDegree := by
    rw [Multiset.toFinset_sum_count_eq, hp.natDegree_eq_card_roots]
  have hSpos : ∀ r ∈ S, 1 ≤ Multiset.count r p.roots := by
    intro r hr
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
  have hSne : 1 ≤ S.card := by
    have hrc : p.roots.card = p.natDegree := hp.natDegree_eq_card_roots.symm
    have hne : p.roots ≠ 0 := by
      intro h; rw [h, Multiset.card_zero] at hrc; omega
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨r, hr⟩
    exact Finset.one_le_card.mpr ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hSle : S.card ≤ p.natDegree := by
    calc S.card = ∑ _r ∈ S, 1 := by simp
      _ ≤ ∑ r ∈ S, Multiset.count r p.roots := Finset.sum_le_sum hSpos
      _ = p.natDegree := hScard_sum
  let L : List ℝ := S.sort (· ≤ ·)
  have hLlen : L.length = S.card := Finset.length_sort _
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort _
  have hLstrict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    intro i j hi hj hij
    have h1 : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp hle i j hi hj hij
    have h2 : L[i] ≠ L[j] := List.pairwise_iff_getElem.mp hnd i j hi hj hij
    exact lt_of_le_of_ne h1 h2
  have hex : ∀ i : Fin (L.length - 1),
      ∃ ξ : ℝ, L[i.1] < ξ ∧ ξ < L[i.1 + 1] ∧ (derivative p).eval ξ = 0 := by
    intro i
    have hi1 : i.1 < L.length := by omega
    have hi2 : i.1 + 1 < L.length := by omega
    have hlt : L[i.1] < L[i.1 + 1] := hLstrict i.1 (i.1 + 1) hi1 hi2 (Nat.lt_succ_self _)
    have ha : p.eval L[i.1] = 0 := by
      have hm : L[i.1] ∈ p.roots := Multiset.mem_toFinset.mp ((hLmem _).mp (List.getElem_mem hi1))
      exact (mem_roots hp0).mp hm
    have hb : p.eval L[i.1 + 1] = 0 := by
      have hm : L[i.1 + 1] ∈ p.roots := Multiset.mem_toFinset.mp ((hLmem _).mp (List.getElem_mem hi2))
      exact (mem_roots hp0).mp hm
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξd⟩ :=
      exists_deriv_eq_zero hlt p.continuous.continuousOn (by rw [ha, hb])
    rw [Polynomial.deriv] at hξd
    exact ⟨ξ, hξ1, hξ2, hξd⟩
  choose ξ hξ1 hξ2 hξroot using hex
  have hξ_inj : Function.Injective ξ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : ξ i < L[i.1 + 1] := hξ2 i
      have h2 : L[i.1 + 1] ≤ L[j.1] := by
        by_cases heq : i.1 + 1 = j.1
        · simp [heq]
        · exact le_of_lt (hLstrict (i.1 + 1) j.1 (by omega) (by omega) (by omega))
      have h3 : L[j.1] < ξ j := hξ1 j
      linarith
    · have h1 : ξ j < L[j.1 + 1] := hξ2 j
      have h2 : L[j.1 + 1] ≤ L[i.1] := by
        by_cases heq : j.1 + 1 = i.1
        · simp [heq]
        · exact le_of_lt (hLstrict (j.1 + 1) i.1 (by omega) (by omega) (by omega))
      have h3 : L[i.1] < ξ i := hξ1 i
      linarith
  have hξ_not_mem : ∀ i : Fin (L.length - 1), ξ i ∉ S := by
    intro i hmem
    have hmL : ξ i ∈ L := (hLmem _).mpr hmem
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmL
    have hk_gt : i.1 < k := by
      by_contra hle; push Not at hle
      have : L[k] ≤ L[i.1] := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hLstrict k i.1 hk (by omega) hlt)
      linarith [hξ1 i]
    have hk_lt : k < i.1 + 1 := by
      by_contra hge; push Not at hge
      have : L[i.1 + 1] ≤ L[k] := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hLstrict (i.1 + 1) k (by omega) hk hlt)
      linarith [hξ2 i]
    omega
  let T : Finset ℝ := Finset.univ.image ξ
  have hTcard : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_fin, hLlen]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hξ_not_mem i
  have hSbound : p.natDegree - S.card ≤ ∑ r ∈ S, Multiset.count r (derivative p).roots := by
    have hsum_sub : ∑ r ∈ S, (Multiset.count r p.roots - 1) = p.natDegree - S.card := by
      have hadd : (∑ r ∈ S, (Multiset.count r p.roots - 1)) + S.card = p.natDegree := by
        calc (∑ r ∈ S, (Multiset.count r p.roots - 1)) + S.card
            = (∑ r ∈ S, (Multiset.count r p.roots - 1)) + ∑ _r ∈ S, 1 := by simp
          _ = ∑ r ∈ S, ((Multiset.count r p.roots - 1) + 1) := by rw [← Finset.sum_add_distrib]
          _ = ∑ r ∈ S, Multiset.count r p.roots := by
              refine Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hSpos r hr)
          _ = p.natDegree := hScard_sum
      omega
    rw [← hsum_sub]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [count_roots, count_roots]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity p r
  have hTbound : S.card - 1 ≤ ∑ c ∈ T, Multiset.count c (derivative p).roots := by
    rw [← hTcard]
    calc T.card = ∑ _c ∈ T, 1 := by simp
      _ ≤ ∑ c ∈ T, Multiset.count c (derivative p).roots := by
        refine Finset.sum_le_sum fun c hc => ?_
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        rw [count_roots]
        exact (rootMultiplicity_pos hdp0).mpr (hξroot i)
  have htotal : (p.natDegree - S.card) + (S.card - 1) ≤
      ∑ x ∈ S ∪ T, Multiset.count x (derivative p).roots := by
    rw [Finset.sum_union hdisj]
    exact Nat.add_le_add hSbound hTbound
  have hle_card := multiset_sum_count_le_card (derivative p).roots (S ∪ T)
  omega

private lemma step_derivative {Q : Polynomial ℝ}
    (hS : Q.Splits) (h0 : 0 < Q.eval 0) (h1 : 0 < (derivative Q).eval 0)
    (hno : ∀ r ∈ Q.roots, ¬ (-1 < r ∧ r ≤ 0)) :
    (derivative Q).Splits ∧ ∀ r ∈ (derivative Q).roots, ¬ (-1 < r ∧ r ≤ 0) := by
  refine ⟨splits_derivative hS, ?_⟩
  intro r hr ⟨hr1, hr2⟩
  have hQne : derivative Q ≠ 0 := by
    intro h; rw [h, eval_zero] at h1; linarith
  have hroot : (derivative Q).eval r = 0 := (mem_roots hQne).mp hr
  set s := Q.roots.map (fun a => -a⁻¹)
  have hs : ∀ w ∈ s, w ≤ 1 := invRoots_le_one (ne_of_gt h0) hno
  have hQeq : Q = C (Q.eval 0) * msPoly s := splits_eq_eval_zero_mul_msPoly hS (ne_of_gt h0)
  have hderivQ : derivative Q = C (Q.eval 0) * derivative (msPoly s) := by
    conv_lhs => rw [hQeq]
    rw [derivative_C_mul]
  have hsum_pos : 0 < s.sum := by
    have hms1 : (derivative (msPoly s)).eval 0 = s.sum := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp [(msPoly_coeff_identities s).2.1]
    have hval : (derivative Q).eval 0 = Q.eval 0 * s.sum := by
      rw [hderivQ, eval_mul, eval_C, hms1]
    nlinarith
  obtain ⟨hpos, hbound⟩ := msPoly_deriv_bound s hs hr1 hr2
  have : 0 < (derivative Q).eval r := by
    rw [hderivQ, eval_mul, eval_C]
    exact mul_pos h0 (lt_of_lt_of_le (mul_pos hsum_pos hpos) hbound)
  linarith

private lemma prodPoly_good {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, y j ≤ 1) :
    let P := ∏ j : Fin n, (1 + C (y j) * X)
    P.Splits ∧ ∀ r ∈ P.roots, ¬ (-1 < r ∧ r ≤ 0) := by
  intro P
  refine ⟨?_, ?_⟩
  · apply Splits.prod
    intro j _
    apply Splits.of_natDegree_le_one
    calc (1 + C (y j) * X).natDegree
        ≤ max (1 : Polynomial ℝ).natDegree (C (y j) * X).natDegree := natDegree_add_le _ _
      _ ≤ 1 := by
        simp only [natDegree_one, max_le_iff, zero_le, true_and]
        exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro r hr ⟨hr1, hr2⟩
    have hP0 : P.eval 0 = 1 := by
      simp [P, eval_prod]
    have hPne : P ≠ 0 := fun h => by rw [h, eval_zero] at hP0; norm_num at hP0
    have hroot : P.eval r = 0 := (mem_roots hPne).mp hr
    have hpos : 0 < P.eval r := by
      rw [show P.eval r = ∏ j : Fin n, (1 + y j * r) by simp [P, eval_prod]]
      apply Finset.prod_pos
      intro j _
      have := hy j
      nlinarith
    linarith

private lemma iter_deriv_good {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, y j ≤ 1) :
    ∀ k : ℕ, (∀ i ≤ k, 0 < e y i) →
      let P := ∏ j : Fin n, (1 + C (y j) * X)
      ((derivative^[k] P).Splits ∧ ∀ r ∈ (derivative^[k] P).roots, ¬ (-1 < r ∧ r ≤ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using prodPoly_good y hy
  | succ k ih =>
    intro hpos
    have hprev := ih (fun i hi => hpos i (Nat.le_succ_of_le hi))
    set P := ∏ j : Fin n, (1 + C (y j) * X)
    have hcoeffP : ∀ m, P.coeff m = e y m := fun m => finset_prod_one_add_coeff Finset.univ y m
    have hev : ∀ j, (derivative^[j] P).eval 0 = (j.factorial : ℝ) * e y j := by
      intro j
      rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
        nsmul_eq_mul, hcoeffP]
    have h0 : 0 < (derivative^[k] P).eval 0 := by
      rw [hev k]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (hpos k (Nat.le_succ k))
    have h1 : 0 < (derivative (derivative^[k] P)).eval 0 := by
      rw [← Function.iterate_succ_apply' derivative k P, hev (k + 1)]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))) (hpos (k + 1) le_rfl)
    have hstep := step_derivative hprev.1 h0 h1 hprev.2
    simpa only [Function.iterate_succ_apply'] using hstep

private lemma deriv_k_ineqs {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, y j ≤ 1) (k : ℕ)
    (hpos : ∀ i ≤ k, 0 < e y i) :
    let E1 := (k + 1 : ℝ) * e y (k + 1) / e y k
    let E2 := (k + 1 : ℝ) * (k + 2 : ℝ) / 2 * (e y (k + 2) / e y k)
    let E3 := (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) / 6 * (e y (k + 3) / e y k)
    0 ≤ E1 ^ 2 - 2 * E2 ∧
    0 ≤ (E1 ^ 2 - 2 * E2) - (E1 ^ 3 - 3 * E1 * E2 + 3 * E3) := by
  set P := ∏ j : Fin n, (1 + C (y j) * X)
  set Q := derivative^[k] P
  have hgood := iter_deriv_good y hy k hpos
  have hcoeffP : ∀ m, P.coeff m = e y m := fun m => finset_prod_one_add_coeff Finset.univ y m
  have hQcoeff : ∀ m, Q.coeff m = ((m + k).descFactorial k : ℝ) * e y (m + k) := by
    intro m
    rw [coeff_iterate_derivative, nsmul_eq_mul, hcoeffP]
  have hQ0 : Q.eval 0 = (k.factorial : ℝ) * e y k := by
    rw [← coeff_zero_eq_eval_zero, hQcoeff 0, zero_add, Nat.descFactorial_self]
  have hek : 0 < e y k := hpos k le_rfl
  have hkfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hQ0pos : 0 < Q.eval 0 := by rw [hQ0]; exact mul_pos hkfac hek
  set s := Q.roots.map (fun r => -r⁻¹)
  have hs : ∀ w ∈ s, w ≤ 1 := invRoots_le_one (ne_of_gt hQ0pos) hgood.2
  have hQeq : Q = C (Q.eval 0) * msPoly s :=
    splits_eq_eval_zero_mul_msPoly hgood.1 (ne_of_gt hQ0pos)
  have hms_coeff : ∀ m, (msPoly s).coeff m = Q.coeff m / Q.eval 0 := by
    intro m
    have h1 : Q.coeff m = Q.eval 0 * (msPoly s).coeff m := by
      conv_lhs => rw [hQeq]
      rw [coeff_C_mul]
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hQ0pos)]
  have hdf1 : ((1 + k).descFactorial k : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    have : (1 + k).descFactorial k = (k + 1) * k.factorial := by
      rw [Nat.add_comm, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right]
      ring
    exact_mod_cast this
  have hdf2 : ((2 + k).descFactorial k : ℝ) = (k + 1 : ℝ) * (k + 2 : ℝ) / 2 * (k.factorial : ℝ) := by
    have : 2 * (2 + k).descFactorial k = (k + 1) * (k + 2) * k.factorial := by
      have h1 : (k + 2).descFactorial k = k.factorial * (k + 2).choose k :=
        Nat.descFactorial_eq_factorial_mul_choose (k + 2) k
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k 2)
      have hsub : k + 2 - k = 2 := by omega
      rw [hsub] at h2
      have hfac2 : Nat.factorial 2 = 2 := by decide
      rw [hfac2] at h2
      have hfac_k2 : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
        simp [Nat.factorial_succ]
      rw [Nat.add_comm 2 k, h1]
      linarith
    have hR : (2 : ℝ) * ((2 + k).descFactorial k : ℝ) =
        ((k + 1 : ℝ) * (k + 2 : ℝ)) * (k.factorial : ℝ) := by exact_mod_cast this
    linarith
  have hdf3 : ((3 + k).descFactorial k : ℝ) =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) / 6 * (k.factorial : ℝ) := by
    have : 6 * (3 + k).descFactorial k = (k + 1) * (k + 2) * (k + 3) * k.factorial := by
      have h1 : (k + 3).descFactorial k = k.factorial * (k + 3).choose k :=
        Nat.descFactorial_eq_factorial_mul_choose (k + 3) k
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k 3)
      have hsub : k + 3 - k = 3 := by omega
      rw [hsub] at h2
      have hfac3 : Nat.factorial 3 = 6 := by decide
      rw [hfac3] at h2
      have hfac_k3 : (k + 3).factorial = (k + 3) * ((k + 2) * ((k + 1) * k.factorial)) := by
        simp [Nat.factorial_succ]
      rw [Nat.add_comm 3 k, h1]
      linarith
    have hR : (6 : ℝ) * ((3 + k).descFactorial k : ℝ) =
        ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) * (k.factorial : ℝ) := by exact_mod_cast this
    linarith
  have hc1 : (msPoly s).coeff 1 = (k + 1 : ℝ) * e y (k + 1) / e y k := by
    rw [hms_coeff 1, hQcoeff 1, hQ0, hdf1, Nat.add_comm 1 k]
    field_simp [ne_of_gt hkfac, ne_of_gt hek]
  have hc2 : (msPoly s).coeff 2 = (k + 1 : ℝ) * (k + 2 : ℝ) / 2 * (e y (k + 2) / e y k) := by
    rw [hms_coeff 2, hQcoeff 2, hQ0, hdf2, Nat.add_comm 2 k]
    field_simp [ne_of_gt hkfac, ne_of_gt hek]
  have hc3 : (msPoly s).coeff 3 =
      (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) / 6 * (e y (k + 3) / e y k) := by
    rw [hms_coeff 3, hQcoeff 3, hQ0, hdf3, Nat.add_comm 3 k]
    field_simp [ne_of_gt hkfac, ne_of_gt hek]
  refine ⟨?_, ?_⟩
  · simpa only [hc1, hc2] using msPoly_ineq_p2 s
  · simpa only [hc1, hc2, hc3] using msPoly_ineq_p2_sub_p3 s hs

theorem OMA.solution : type_of% @OMA.S_mo_476077.main := by
  intro m n x hm hmn hle he1 hnonneg k hk1 hkm
  set d : ℕ := m - 1 with hd_def
  have hd1 : 1 ≤ d := by omega
  have hd_cast : (d : ℝ) = (m : ℝ) - 1 := by
    rw [hd_def, Nat.cast_sub (by omega), Nat.cast_one]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let y : Fin n → ℝ := fun j => (d : ℝ) * x j
  have hy_le : ∀ j, y j ≤ 1 := by
    intro j
    have hj := hle j
    rw [← hd_cast] at hj
    have := mul_le_mul_of_nonneg_left hj (le_of_lt hd_pos)
    rwa [mul_one_div_cancel (ne_of_gt hd_pos)] at this
  have hey_scale : ∀ j, e y j = (d : ℝ) ^ j * e x j := fun j => e_scale x (d : ℝ) j
  have hey0 : e y 0 = 1 := e_zero y
  have hey1 : e y 1 = (d : ℝ) := by rw [hey_scale 1, pow_one, he1, mul_one]
  have hey_nonneg : ∀ j, j ≤ d + 1 → 0 ≤ e y j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hey0]; norm_num
    · rw [hey_scale j]
      exact mul_nonneg (pow_nonneg (le_of_lt hd_pos) j) (hnonneg j hjpos (by omega))
  let r : ℕ → ℝ := fun j => ((j + 1 : ℕ) : ℝ) * e y (j + 1) / e y j
  let δ : ℕ → ℝ := fun j => r j - r (j + 1) - 1
  have hr0 : r 0 = (d : ℝ) := by
    simp [r, hey0, hey1]
  have hstep_rec : ∀ j, (∀ i ≤ j + 2, 0 < e y i) →
      r (j + 1) ≤ r j ∧
      (2 * r j - r (j + 1)) * δ j ≤ r (j + 1) * δ (j + 1) := by
    intro j hpos
    have hpos_j : ∀ i ≤ j, 0 < e y i := fun i hi => hpos i (by omega)
    obtain ⟨hA, hB⟩ := deriv_k_ineqs y hy_le j hpos_j
    have hej : 0 < e y j := hpos j (by omega)
    have hej1 : 0 < e y (j + 1) := hpos (j + 1) (by omega)
    have hej2 : 0 < e y (j + 2) := hpos (j + 2) le_rfl
    have hrj_pos : 0 < r j := by
      dsimp only [r]
      exact div_pos (mul_pos (by positivity) hej1) hej
    have hE1 : (j + 1 : ℝ) * e y (j + 1) / e y j = r j := by simp [r]
    have hE2 : (j + 1 : ℝ) * (j + 2 : ℝ) / 2 * (e y (j + 2) / e y j) = r j * r (j + 1) / 2 := by
      dsimp only [r]; push_cast
      field_simp [ne_of_gt hej, ne_of_gt hej1]
      ring
    have hE3 : (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) / 6 * (e y (j + 3) / e y j) =
        r j * r (j + 1) * r (j + 2) / 6 := by
      dsimp only [r]; push_cast
      field_simp [ne_of_gt hej, ne_of_gt hej1, ne_of_gt hej2]
      ring
    rw [hE1, hE2] at hA
    rw [hE1, hE2, hE3] at hB
    have hr_le : r (j + 1) ≤ r j := by nlinarith
    have hrec : (2 * r j - r (j + 1)) * δ j ≤ r (j + 1) * δ (j + 1) := by
      have hid : (r j ^ 2 - 2 * (r j * r (j + 1) / 2)) -
          (r j ^ 3 - 3 * r j * (r j * r (j + 1) / 2) + 3 * (r j * r (j + 1) * r (j + 2) / 6)) =
          r j / 2 * (r (j + 1) * δ (j + 1) - (2 * r j - r (j + 1)) * δ j) := by
        dsimp only [δ]; ring
      rw [hid] at hB
      nlinarith
    exact ⟨hr_le, hrec⟩
  have hall_pos : ∀ i ≤ d, 0 < e y i := by
    by_contra hnot
    push Not at hnot
    let K := Nat.find (show ∃ i, i ≤ d ∧ e y i ≤ 0 from hnot)
    have hKspec : K ≤ d ∧ e y K ≤ 0 := Nat.find_spec (show ∃ i, i ≤ d ∧ e y i ≤ 0 from hnot)
    have hKmin : ∀ i < K, 0 < e y i := by
      intro i hi
      by_contra hle0; push Not at hle0
      exact Nat.find_min (show ∃ i, i ≤ d ∧ e y i ≤ 0 from hnot) hi ⟨by omega, hle0⟩
    have hK0 : e y K = 0 := le_antisymm hKspec.2 (hey_nonneg K (by omega))
    have hK2 : 2 ≤ K := by
      by_contra hlt; push Not at hlt
      interval_cases K
      · linarith [hey0, hK0]
      · linarith [hey1, hd_pos, hK0]
    have hKp1_zero : e y (K + 1) = 0 := by
      have hposKm1 : ∀ i ≤ K - 1, 0 < e y i := fun i hi => hKmin i (by omega)
      obtain ⟨hA, _⟩ := deriv_k_ineqs y hy_le (K - 1) hposKm1
      have h1 : K - 1 + 1 = K := by omega
      have h2 : K - 1 + 2 = K + 1 := by omega
      rw [h1, h2, hK0] at hA
      have hKm1_pos : 0 < e y (K - 1) := hKmin (K - 1) (by omega)
      have hfac_pos : (0 : ℝ) < ((K - 1 : ℕ) + 1 : ℝ) * ((K - 1 : ℕ) + 2 : ℝ) := by positivity
      have hle0 : e y (K + 1) ≤ 0 := by
        have hA' : 0 ≤ -(((K - 1 : ℕ) + 1 : ℝ) * ((K - 1 : ℕ) + 2 : ℝ) *
            (e y (K + 1) / e y (K - 1))) := by
          have : ((↑(K - 1) + 1 : ℝ) * 0 / e y (K - 1)) ^ 2 -
              2 * ((↑(K - 1) + 1 : ℝ) * (↑(K - 1) + 2 : ℝ) / 2 * (e y (K + 1) / e y (K - 1))) =
              -(((↑(K - 1) + 1 : ℝ) * (↑(K - 1) + 2 : ℝ)) * (e y (K + 1) / e y (K - 1))) := by ring
          linarith
        have hdiv : e y (K + 1) / e y (K - 1) ≤ 0 := by nlinarith
        exact (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
      exact le_antisymm hle0 (hey_nonneg (K + 1) (by omega))
    have hδ_end : δ (K - 2) ≤ 0 := by
      have hposKm2 : ∀ i ≤ K - 2, 0 < e y i := fun i hi => hKmin i (by omega)
      obtain ⟨_, hB⟩ := deriv_k_ineqs y hy_le (K - 2) hposKm2
      have h1 : K - 2 + 1 = K - 1 := by omega
      have h2 : K - 2 + 2 = K := by omega
      have h3 : K - 2 + 3 = K + 1 := by omega
      have hrKm2_pos : 0 < r (K - 2) := by
        dsimp only [r]
        rw [h1]
        exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (hKmin (K - 1) (by omega)))
          (hKmin (K - 2) (by omega))
      have hrKm1_zero : r (K - 1) = 0 := by
        dsimp only [r]
        rw [show K - 1 + 1 = K by omega, hK0, mul_zero, zero_div]
      have hE1 : ((K - 2 : ℕ) + 1 : ℝ) * e y (K - 2 + 1) / e y (K - 2) = r (K - 2) := by
        simp [r]
      rw [hE1, h2, h3, hK0, hKp1_zero] at hB
      simp only [zero_div, mul_zero, sub_zero, add_zero] at hB
      have hrle1 : r (K - 2) ≤ 1 := by
        have : r (K - 2) ^ 2 - r (K - 2) ^ 3 = r (K - 2) ^ 2 * (1 - r (K - 2)) := by ring
        nlinarith [sq_pos_of_pos hrKm2_pos]
      dsimp only [δ]
      rw [h1, hrKm1_zero]
      linarith
    have hδ_neg : ∀ j ≤ K - 2, δ j ≤ 0 := by
      intro j hj
      by_contra hpos_j; push Not at hpos_j
      have hprop : ∀ t, j + t ≤ K - 2 → 0 < δ (j + t) := by
        intro t
        induction t with
        | zero => intro _; simpa using hpos_j
        | succ t iht =>
          intro hlt
          have hjt := iht (by omega)
          have hpos2 : ∀ i ≤ j + t + 2, 0 < e y i := fun i hi => hKmin i (by omega)
          obtain ⟨hrle, hrec⟩ := hstep_rec (j + t) hpos2
          have hr1_pos : 0 < r (j + t + 1) := by
            dsimp only [r]
            exact div_pos (mul_pos (by positivity) (hKmin (j + t + 2) (by omega)))
              (hKmin (j + t + 1) (by omega))
          have hcoef : 0 < 2 * r (j + t) - r (j + t + 1) := by linarith
          have hprod_pos : 0 < r (j + t + 1) * δ (j + t + 1) :=
            lt_of_lt_of_le (mul_pos hcoef hjt) hrec
          have : 0 < δ (j + t + 1) := by nlinarith
          simpa [Nat.add_assoc] using this
      have := hprop (K - 2 - j) (by omega)
      rw [show j + (K - 2 - j) = K - 2 by omega] at this
      linarith
    have htele : ∀ j ≤ K - 1, r 0 - r j ≤ (j : ℝ) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hdj := hδ_neg j (by omega)
        dsimp only [δ] at hdj
        push_cast
        linarith
    have hfinal := htele (K - 1) le_rfl
    have hrKm1_zero : r (K - 1) = 0 := by
      dsimp only [r]
      rw [show K - 1 + 1 = K by omega, hK0, mul_zero, zero_div]
    rw [hr0, hrKm1_zero, sub_zero] at hfinal
    have hKcast : ((K - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have : K - 1 ≤ d - 1 := by omega
      have h1 : ((K - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub hd1, Nat.cast_one] at h1
      exact h1
    linarith
  have hrd_nonneg : 0 ≤ r d := by
    dsimp only [r]
    exact div_nonneg (mul_nonneg (by positivity) (hey_nonneg (d + 1) le_rfl))
      (le_of_lt (hall_pos d le_rfl))
  have hδ_step : ∀ j, j + 2 ≤ d → 0 < δ j → 0 < δ (j + 1) := by
    intro j hj hδj
    obtain ⟨hrle, hrec⟩ := hstep_rec j (fun i hi => hall_pos i (by omega))
    have hr1_pos : 0 < r (j + 1) := by
      dsimp only [r]
      exact div_pos (mul_pos (by positivity) (hall_pos (j + 2) (by omega)))
        (hall_pos (j + 1) (by omega))
    have hcoef : 0 < 2 * r j - r (j + 1) := by linarith
    have hprod_pos : 0 < r (j + 1) * δ (j + 1) := lt_of_lt_of_le (mul_pos hcoef hδj) hrec
    nlinarith
  have hr_lower : ∀ j ≤ d, (d : ℝ) - (j : ℝ) ≤ r j := by
    intro j hj
    by_cases hcase : ∀ i < j, δ i ≤ 0
    · have htele : ∀ t ≤ j, r 0 - r t ≤ (t : ℝ) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro ht
          have hprev := iht (by omega)
          have hdt := hcase t (by omega)
          dsimp only [δ] at hdt
          push_cast
          linarith
      have := htele j le_rfl
      rw [hr0] at this
      linarith
    · push Not at hcase
      rcases hcase with ⟨i0, hi0, hδi0⟩
      have hδ_after : ∀ s, i0 + s < d → 0 < δ (i0 + s) := by
        intro s
        induction s with
        | zero => intro _; simpa using hδi0
        | succ s ihs =>
          intro hlt
          have h1 := ihs (by omega)
          have h2 := hδ_step (i0 + s) (by omega) h1
          simpa [Nat.add_assoc] using h2
      have hδ_from_j : ∀ t, j ≤ t → t < d → 0 < δ t := by
        intro t hjt htd
        have := hδ_after (t - i0) (by omega)
        rwa [show i0 + (t - i0) = t by omega] at this
      have htele_up : ∀ s, j + s ≤ d → (s : ℝ) ≤ r j - r (j + s) := by
        intro s
        induction s with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs
          have hprev := ihs (by omega)
          have hdjs := hδ_from_j (j + s) (by omega) (by omega)
          dsimp only [δ] at hdjs
          have hstep : 1 < r (j + s) - r (j + s + 1) := by linarith
          push_cast
          rw [show j + (s + 1) = j + s + 1 by omega]
          linarith
      have hfin := htele_up (d - j) (by omega)
      rw [show j + (d - j) = d by omega, Nat.cast_sub hj] at hfin
      linarith
  have hchoose_le : ∀ j ≤ d, (d.choose j : ℝ) ≤ e y j := by
    intro j
    induction j with
    | zero => intro _; simp [hey0]
    | succ j ihj =>
      intro hj
      have hprev := ihj (by omega)
      have hrj := hr_lower j (by omega)
      have hej_pos : 0 < e y j := hall_pos j (by omega)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((d : ℝ) - (j : ℝ)) * e y j ≤ ((j + 1 : ℕ) : ℝ) * e y (j + 1) := by
        dsimp only [r] at hrj
        rwa [le_div_iff₀ hej_pos] at hrj
      have hdj_nonneg : 0 ≤ (d : ℝ) - (j : ℝ) := by
        have : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hstep1 : ((d : ℝ) - (j : ℝ)) * (d.choose j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * e y (j + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hprev hdj_nonneg) hmul
      have hbinom : ((j + 1 : ℕ) : ℝ) * (d.choose (j + 1) : ℝ) =
          ((d : ℝ) - (j : ℝ)) * (d.choose j : ℝ) := by
        have hnat : (j + 1) * d.choose (j + 1) = (d - j) * d.choose j := by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq d j
        have hR : ((j + 1 : ℕ) : ℝ) * (d.choose (j + 1) : ℝ) =
            ((d - j : ℕ) : ℝ) * (d.choose j : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega)] at hR
        exact hR
      rw [← hbinom] at hstep1
      exact le_of_mul_le_mul_left hstep1 hj1_pos
  have hfinal := hchoose_le k (by omega)
  rw [hey_scale k] at hfinal
  rw [← hd_cast, div_le_iff₀ (pow_pos hd_pos k), mul_comm]
  exact hfinal
