import OMAReductions.R_arxiv_2610_22151_R1

namespace OMA.P_arxiv_2610_22151_R1_H1

open OMA.S_arxiv_2610_22151 OMA.R_arxiv_2610_22151_R1
open private Rows Boxes Tabloid isPartition dominates polytabloid specht energy minEigenvalue from
  OMAStatements.S_arxiv_2610_22151
open scoped BigOperators

private lemma mass_pos {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) :
    0 < ∑ t, (x t) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  exact Finset.sum_pos' (fun t _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private lemma local_range {n : ℕ} (i j : Fin n) (x : Tabloid n → ℝ) :
    let Q := ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))
    0 ≤ Q ∧ Q ≤ 2 * ∑ t, (x t) ^ 2 := by
  classical
  let s : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ Equiv.swap i j
      invFun := fun t => t ∘ Equiv.swap i j
      left_inv := fun t => by funext u; simp
      right_inv := fun t => by funext u; simp }
  let y := fun t => x (s t)
  have hy : ∑ t, y t ^ 2 = ∑ t, x t ^ 2 := Equiv.sum_comp s (fun t => x t ^ 2)
  have h1 : 0 ≤ ∑ t, (x t + y t) ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ t, (x t - y t) ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hadd (t : Tabloid n) : (x t + y t) ^ 2 = x t ^ 2 + y t ^ 2 + 2 * (x t * y t) := by ring
  have hsub (t : Tabloid n) : (x t - y t) ^ 2 = x t ^ 2 + y t ^ 2 - 2 * (x t * y t) := by ring
  simp only [hadd, hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy]
    at h1 h2
  change 0 ≤ ∑ t, x t * (x t - y t) ∧ (∑ t, x t * (x t - y t)) ≤ _
  simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  constructor <;> linarith

private lemma energy_nonneg {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i < j → 0 ≤ w i j) (x : Tabloid n → ℝ) :
    0 ≤ energy w x := by
  unfold energy
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j hj
  exact mul_nonneg (hw i j (Finset.mem_filter.mp hj).2) (local_range i j x).1

private lemma rayleigh_bddBelow {n : ℕ} (shape : Rows n) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    BddBelow {r | ∃ x ∈ specht shape, x ≠ 0 ∧ r = energy w x / (∑ tab : Tabloid n, (x tab) ^ 2)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, hxn, rfl⟩
  exact div_nonneg (energy_nonneg hw x) (mass_pos hxn).le

private lemma polytabloid_trans_perm {n : ℕ} {shape : Rows n}
    (T : Boxes shape ≃ Fin n) (s : Equiv.Perm (Fin n)) (tab : Tabloid n) :
    polytabloid (T.trans s) tab = polytabloid T (tab ∘ s) := by
  classical
  unfold polytabloid
  rw [Finset.sum_filter, Finset.sum_filter]
  let conj : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => s.symm * g * s
      invFun := fun g => s * g * s.symm
      left_inv := fun g => by ext k; simp [Equiv.Perm.mul_apply]
      right_inv := fun g => by ext k; simp [Equiv.Perm.mul_apply] }
  refine Fintype.sum_equiv conj _ _ fun g => ?_
  have hconj_symm (k : Fin n) : (conj g).symm k = s.symm (g.symm (s k)) := by
    change (s⁻¹ * g * s)⁻¹ k = s⁻¹ (g⁻¹ (s k))
    simp [mul_inv_rev, Equiv.Perm.mul_apply]
  have hcol : (∀ i, ((T.trans s).symm (g i)).val.2 = ((T.trans s).symm i).val.2) ↔
      (∀ i, (T.symm ((conj g) i)).val.2 = (T.symm i).val.2) := by
    constructor
    · intro h i
      simpa [conj, Equiv.Perm.mul_apply, Equiv.symm_trans_apply] using h (s i)
    · intro h i
      simpa [conj, Equiv.Perm.mul_apply, Equiv.symm_trans_apply] using h (s.symm i)
  have htab : (tab = fun i => ((T.trans s).symm (g.symm i)).val.1) ↔
      (tab ∘ s = fun i => (T.symm ((conj g).symm i)).val.1) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (s i)
      simp only [Function.comp_apply, Equiv.symm_trans_apply] at hi ⊢
      rw [hconj_symm]; exact hi
    · intro h
      funext i
      have hi := congrFun h (s.symm i)
      simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply] at hi ⊢
      rw [hconj_symm, Equiv.apply_symm_apply] at hi; exact hi
  have hsgn : Equiv.Perm.sign (conj g) = Equiv.Perm.sign g := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [conj, map_mul, h]
  by_cases hc : ∀ i, ((T.trans s).symm (g i)).val.2 = ((T.trans s).symm i).val.2
  · rw [if_pos hc, if_pos (hcol.mp hc)]
    by_cases ht : tab = fun i => ((T.trans s).symm (g.symm i)).val.1
    · rw [if_pos ht, if_pos (htab.mp ht), hsgn]
    · rw [if_neg ht, if_neg (mt htab.mpr ht)]
  · rw [if_neg hc, if_neg (mt hcol.mpr hc)]

private lemma incident_energy_bound {n : ℕ} {x : Tabloid n → ℝ}
    {p q j : Fin n} (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q)
    (hinv : ∀ t, x (t ∘ Equiv.swap p q) = x t) :
    2 * ∑ t, x t * (x t - x (t ∘ Equiv.swap p j)) ≤ 3 * ∑ t, (x t) ^ 2 := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap p q
  let t1 : Equiv.Perm (Fin n) := Equiv.swap p j
  let t2 : Equiv.Perm (Fin n) := Equiv.swap q j
  let S1 : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ t1
      invFun := fun t => t ∘ t1
      left_inv := fun t => by funext u; simp [t1]
      right_inv := fun t => by funext u; simp [t1] }
  let S2 : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ t2
      invFun := fun t => t ∘ t2
      left_inv := fun t => by funext u; simp [t2]
      right_inv := fun t => by funext u; simp [t2] }
  let Ss : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ s
      invFun := fun t => t ∘ s
      left_inv := fun t => by funext u; simp [s]
      right_inv := fun t => by funext u; simp [s] }
  have h1sq : ∑ t, x (t ∘ t1) ^ 2 = ∑ t, x t ^ 2 := Equiv.sum_comp S1 (fun t => x t ^ 2)
  have h2sq : ∑ t, x (t ∘ t2) ^ 2 = ∑ t, x t ^ 2 := Equiv.sum_comp S2 (fun t => x t ^ 2)
  have hst2 : ∀ t : Tabloid n, (t ∘ s) ∘ t2 = (t ∘ t1) ∘ s := by
    intro t; funext u
    simp only [Function.comp_apply, s, t1, t2]
    by_cases hup : u = p
    · subst hup
      rw [Equiv.swap_apply_of_ne_of_ne hpq hjp.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hpq.symm hjq.symm]
    · by_cases huq : u = q
      · subst huq
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hjp hjq,
          Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases huj : u = j
        · subst huj
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hjp hjq, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne, hup, huq, huj]
  have h12_eq : ∑ t, x t * x (t ∘ t2) = ∑ t, x t * x (t ∘ t1) := by
    have hcomp := Equiv.sum_comp Ss (fun t => x t * x (t ∘ t2))
    rw [← hcomp]
    apply Finset.sum_congr rfl; intro t _
    change x (t ∘ s) * x ((t ∘ s) ∘ t2) = x t * x (t ∘ t1)
    rw [hinv t, hst2 t, hinv (t ∘ t1)]
  have ht1t2s : ∀ t : Tabloid n, ((t ∘ t1) ∘ t2) ∘ s = t ∘ t2 := by
    intro t; funext u
    simp only [Function.comp_apply, s, t1, t2]
    by_cases hup : u = p
    · subst hup
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hpq hjp.symm]
    · by_cases huq : u = q
      · subst huq
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpq hjp.symm,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases huj : u = j
        · subst huj
          rw [Equiv.swap_apply_of_ne_of_ne hjp hjq, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hpq.symm hjq.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hup, huq, huj]
  have hcross : ∑ t, x (t ∘ t1) * x (t ∘ t2) = ∑ t, x t * x (t ∘ t1) := by
    have hcomp := Equiv.sum_comp S1 (fun t => x (t ∘ t1) * x (t ∘ t2))
    rw [← hcomp, ← h12_eq]
    apply Finset.sum_congr rfl; intro t _
    change x ((t ∘ t1) ∘ t1) * x ((t ∘ t1) ∘ t2) = x t * x (t ∘ t2)
    have hinv1 : (t ∘ t1) ∘ t1 = t := by funext u; simp [t1]
    rw [hinv1, ← hinv ((t ∘ t1) ∘ t2), ht1t2s t]
  have hnn : 0 ≤ ∑ t, (x t + x (t ∘ t1) + x (t ∘ t2)) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hexp (t : Tabloid n) : (x t + x (t ∘ t1) + x (t ∘ t2)) ^ 2 =
      x t ^ 2 + x (t ∘ t1) ^ 2 + x (t ∘ t2) ^ 2 +
      2 * (x t * x (t ∘ t1)) + 2 * (x t * x (t ∘ t2)) + 2 * (x (t ∘ t1) * x (t ∘ t2)) := by ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h1sq, h2sq, h12_eq, hcross] at hnn
  have hrew : ∑ t, x t * (x t - x (t ∘ t1)) = (∑ t, x t ^ 2) - ∑ t, x t * x (t ∘ t1) := by
    simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  change 2 * ∑ t, x t * (x t - x (t ∘ t1)) ≤ _
  rw [hrew]
  linarith

private lemma exists_swap_invariant_specht {n : ℕ} {σ : Rows n} (hσ : isPartition σ)
    (hn : 2 ≤ n) (hσ0 : 2 ≤ σ ⟨0, by omega⟩) {p q : Fin n} (hpq : p ≠ q) :
    ∃ x ∈ specht σ, x ≠ 0 ∧ ∀ t, x (t ∘ Equiv.swap p q) = x t := by
  classical
  have bound (i : Fin n) : σ i ≤ n := hσ.2 ▸ Finset.single_le_sum (f := σ)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
  let b : Boxes σ ≃ (Σ i : Fin n, Fin (σ i)) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
      invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T0 : Boxes σ ≃ Fin n := b.trans (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hσ.2))
  let b00 : Boxes σ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by show 0 < σ ⟨0, by omega⟩; omega⟩
  let b01 : Boxes σ := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by show 1 < σ ⟨0, by omega⟩; omega⟩
  have hbne : b00 ≠ b01 := by
    intro h
    have h2 : (0 : ℕ) = 1 := congrArg (fun z : Boxes σ => z.val.2.val) h
    omega
  let T1 : Boxes σ ≃ Fin n := T0.trans (Equiv.swap (T0 b00) p)
  have hT1_00 : T1 b00 = p := by simp [T1]
  have hT1_01_ne : T1 b01 ≠ p := by
    rw [← hT1_00]
    exact fun h => hbne (T1.injective h.symm)
  let T : Boxes σ ≃ Fin n := T1.trans (Equiv.swap (T1 b01) q)
  have hT_00 : T b00 = p := by
    simp only [T, Equiv.trans_apply, hT1_00]
    exact Equiv.swap_apply_of_ne_of_ne hT1_01_ne.symm hpq
  have hT_01 : T b01 = q := by simp [T]
  let s : Equiv.Perm (Fin n) := Equiv.swap p q
  let x : Tabloid n → ℝ := polytabloid T + polytabloid (T.trans s)
  refine ⟨x, Submodule.add_mem _ (Submodule.subset_span ⟨T, rfl⟩)
    (Submodule.subset_span ⟨T.trans s, rfl⟩), ?_, ?_⟩
  · let row := fun i : Fin n => (T.symm i).val.1
    let col := fun i : Fin n => (T.symm i).val.2
    have hone : polytabloid T row = 1 := by
      change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun g => ∀ k, col (g k) = col k),
        if row = (fun k => row (g.symm k)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0) = 1
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · have h : row = (fun k => row ((1 : Equiv.Perm (Fin n)).symm k)) := by funext k; rfl
        rw [if_pos h]; simp
      · intro g hg hg1
        apply if_neg; intro hr; apply hg1
        apply Equiv.ext; intro k
        change g k = k
        apply T.symm.injective; apply Subtype.ext; apply Prod.ext
        · simpa only [g.symm_apply_apply] using congrFun hr (g k)
        · exact (Finset.mem_filter.mp hg).2 k
      · simp
    have hrow_p : row p = ⟨0, by omega⟩ := by
      dsimp [row]; rw [← hT_00, Equiv.symm_apply_apply]
    have hrow_q : row q = ⟨0, by omega⟩ := by
      dsimp [row]; rw [← hT_01, Equiv.symm_apply_apply]
    have hrow_s : row ∘ s = row := by
      funext k
      simp only [Function.comp_apply, s]
      by_cases hkp : k = p
      · subst hkp; simp [Equiv.swap_apply_left, hrow_p, hrow_q]
      · by_cases hkq : k = q
        · subst hkq; simp [Equiv.swap_apply_right, hrow_p, hrow_q]
        · simp [Equiv.swap_apply_of_ne_of_ne hkp hkq]
    have hxrow : x row = 2 := by
      change polytabloid T row + polytabloid (T.trans s) row = 2
      rw [polytabloid_trans_perm T s, hrow_s, hone]
      norm_num
    intro hzero
    simp [hzero] at hxrow
  · intro t
    change polytabloid T (t ∘ s) + polytabloid (T.trans s) (t ∘ s) =
      polytabloid T t + polytabloid (T.trans s) t
    rw [polytabloid_trans_perm T s (t ∘ s), polytabloid_trans_perm T s t]
    have hss : (t ∘ s) ∘ s = t := by funext u; simp [s]
    rw [hss, add_comm]

private lemma upper_bound_sigma {n : ℕ} {σ : Rows n} (hσ : isPartition σ)
    (hn : 2 ≤ n) (hσ0 : 2 ≤ σ ⟨0, by omega⟩)
    {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j)
    {p q : Fin n} (hpq : p < q) :
    2 * minEigenvalue σ w ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
        (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (0 : ℝ)
         else if i = p ∨ i = q ∨ j = p ∨ j = q then 3 else 4) := by
  obtain ⟨x, hx, hxn, hinv⟩ := exists_swap_invariant_specht hσ hn hσ0 hpq.ne
  have hm : 0 < ∑ t, (x t) ^ 2 := mass_pos hxn
  have hmin : minEigenvalue σ w ≤ energy w x / ∑ t, (x t) ^ 2 :=
    csInf_le (rayleigh_bddBelow σ hw) ⟨x, hx, hxn, rfl⟩
  have hle : 2 * energy w x ≤
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
        (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (0 : ℝ)
         else if i = p ∨ i = q ∨ j = p ∨ j = q then 3 else 4)) * ∑ t, (x t) ^ 2 := by
    unfold energy
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hwij : 0 ≤ w i j := hw i j hij
    have hcap : 2 * ∑ t, x t * (x t - x (t ∘ Equiv.swap i j)) ≤
        (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (0 : ℝ)
         else if i = p ∨ i = q ∨ j = p ∨ j = q then 3 else 4) * ∑ t, (x t) ^ 2 := by
      split_ifs with h1 h2
      · have hsw : Equiv.swap i j = Equiv.swap p q := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Equiv.swap_comm i j
        simp [hsw, hinv]
      · have hinv' : ∀ t, x (t ∘ Equiv.swap q p) = x t := by
          intro t; rw [Equiv.swap_comm]; exact hinv t
        rcases h2 with rfl | rfl | rfl | rfl
        · have hjq : j ≠ q := fun h => h1 (Or.inl ⟨rfl, h⟩)
          exact incident_energy_bound hpq.ne hij.ne' hjq hinv
        · have hjp : j ≠ p := fun h => h1 (Or.inr ⟨rfl, h⟩)
          exact incident_energy_bound hpq.ne.symm hij.ne' hjp hinv'
        · have hiq : i ≠ q := fun h => h1 (Or.inr ⟨h, rfl⟩)
          rw [Equiv.swap_comm]
          exact incident_energy_bound hpq.ne hij.ne hiq hinv
        · have hip : i ≠ p := fun h => h1 (Or.inl ⟨h, rfl⟩)
          rw [Equiv.swap_comm]
          exact incident_energy_bound hpq.ne.symm hij.ne hip hinv'
      · linarith [(local_range i j x).2]
    have hmul := mul_le_mul_of_nonneg_left hcap hwij
    linarith
  calc 2 * minEigenvalue σ w
      ≤ 2 * (energy w x / ∑ t, (x t) ^ 2) := by linarith
    _ = (2 * energy w x) / ∑ t, (x t) ^ 2 := by ring
    _ ≤ _ := (div_le_iff₀ hm).mpr hle

private def idx0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

private def idxLast {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

private lemma idx0_ne_idxLast {n : ℕ} (hn : 2 ≤ n) : idx0 hn ≠ idxLast hn := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [idx0, idxLast] at hval
  omega

private def row0 {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : Fin n :=
  if k = idxLast hn then idx0 hn else k

private def tab0 {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : Tabloid n :=
  fun i => row0 hn (π.symm i)

private lemma row0_swap_idx0_idxLast {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    row0 hn (Equiv.swap (idx0 hn) (idxLast hn) k) = row0 hn k := by
  dsimp [row0]
  by_cases h0 : k = idx0 hn
  · subst h0; simp [Equiv.swap_apply_left, idx0_ne_idxLast hn]
  · by_cases hL : k = idxLast hn
    · subst hL; simp [Equiv.swap_apply_right, idx0_ne_idxLast hn]
    · simp [Equiv.swap_apply_of_ne_of_ne h0 hL, hL]

private lemma tab0_eq_iff {n : ℕ} (hn : 2 ≤ n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    tab0 hn π₁ = tab0 hn π₂ ↔
      π₂ = π₁ ∨ π₂ = π₁ * Equiv.swap (idx0 hn) (idxLast hn) := by
  constructor
  · intro h
    let g : Equiv.Perm (Fin n) := π₁.symm * π₂
    have hrow : ∀ k : Fin n, row0 hn (g.symm k) = row0 hn k := by
      intro k
      have hk := congrFun h (π₁ k)
      dsimp [tab0] at hk
      have h1 : π₁.symm (π₁ k) = k := π₁.symm_apply_apply k
      have h2 : π₂.symm (π₁ k) = g.symm k := by
        change (π₂⁻¹ * π₁) k = (π₁⁻¹ * π₂)⁻¹ k
        simp [mul_inv_rev]
      rw [h1, h2] at hk
      exact hk.symm
    have hfix : ∀ k : Fin n, k ≠ idx0 hn → k ≠ idxLast hn → g k = k := by
      intro k h0 hL
      have hk := hrow k
      dsimp [row0] at hk
      rw [if_neg hL] at hk
      by_cases hgk : g.symm k = idxLast hn
      · rw [if_pos hgk] at hk
        exact absurd hk.symm h0
      · rw [if_neg hgk] at hk
        calc g k = g (g.symm k) := by rw [hk]
          _ = k := g.apply_symm_apply k
    have hmem : g (idx0 hn) = idx0 hn ∨ g (idx0 hn) = idxLast hn := by
      by_contra hnot
      push Not at hnot
      have hfix' := hfix (g (idx0 hn)) hnot.1 hnot.2
      exact hnot.1 (g.injective hfix')
    have hπ2 : π₂ = π₁ * g := by
      change π₂ = π₁ * (π₁⁻¹ * π₂)
      simp
    rcases hmem with hg0 | hg0
    · left
      have hg1 : g = 1 := by
        apply Equiv.ext; intro k
        by_cases h0 : k = idx0 hn
        · subst h0; simp [hg0]
        · by_cases hL : k = idxLast hn
          · subst hL
            change g (idxLast hn) = idxLast hn
            by_contra hne
            have hne0 : g (idxLast hn) ≠ idx0 hn := by
              rw [← hg0]; exact fun heq => idx0_ne_idxLast hn (g.injective heq).symm
            have hfix' := hfix (g (idxLast hn)) hne0 hne
            exact hne (g.injective hfix')
          · simp [hfix k h0 hL]
      rw [hπ2, hg1, mul_one]
    · right
      have hgL : g (idxLast hn) = idx0 hn := by
        by_contra hne0
        have hneL : g (idxLast hn) ≠ idxLast hn := by
          intro heq
          exact idx0_ne_idxLast hn (g.injective (hg0.trans heq.symm))
        have hfix' := hfix (g (idxLast hn)) hne0 hneL
        exact hneL (g.injective hfix')
      have hgsw : g = Equiv.swap (idx0 hn) (idxLast hn) := by
        apply Equiv.ext; intro k
        by_cases h0 : k = idx0 hn
        · subst h0; simp [hg0]
        · by_cases hL : k = idxLast hn
          · subst hL; simp [hgL]
          · simp [hfix k h0 hL, Equiv.swap_apply_of_ne_of_ne h0 hL]
      rw [hπ2, hgsw]
  · rintro (rfl | rfl)
    · rfl
    · funext i
      dsimp [tab0]
      change row0 hn (π₁.symm i) = row0 hn ((π₁ * Equiv.swap (idx0 hn) (idxLast hn))⁻¹ i)
      rw [mul_inv_rev]
      exact (row0_swap_idx0_idxLast hn (π₁.symm i)).symm

private noncomputable def phiMap {n : ℕ} (hn : 2 ≤ n) :
    (Fin n → ℝ) →ₗ[ℝ] (Tabloid n → ℝ) where
  toFun v tab := ∑ π : Equiv.Perm (Fin n),
    if tab0 hn π = tab then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * v (π (idxLast hn)) else 0
  map_add' u v := by
    funext tab
    simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro π _
    split_ifs <;> ring
  map_smul' c v := by
    funext tab
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro π _
    split_ifs <;> ring

private lemma phiMap_tab0 {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    phiMap hn v (tab0 hn π) =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (v (π (idxLast hn)) - v (π (idx0 hn))) := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap (idx0 hn) (idxLast hn)
  have hne : π ≠ π * s := by
    intro h
    have h1 : s = 1 := by simpa using congrArg (fun g => π.symm * g) h.symm
    have h2 : s (idx0 hn) = idx0 hn := by rw [h1]; rfl
    simp [s, Equiv.swap_apply_left] at h2
    exact idx0_ne_idxLast hn h2.symm
  change (∑ π' : Equiv.Perm (Fin n),
    if tab0 hn π' = tab0 hn π then (((Equiv.Perm.sign π' : ℤˣ) : ℤ) : ℝ) * v (π' (idxLast hn))
    else 0) = _
  rw [Finset.sum_eq_add π (π * s)]
  · have htab : tab0 hn (π * s) = tab0 hn π := ((tab0_eq_iff hn π (π * s)).mpr (Or.inr rfl)).symm
    have hsgn : Equiv.Perm.sign (π * s) = -Equiv.Perm.sign π := by
      rw [map_mul, Equiv.Perm.sign_swap (idx0_ne_idxLast hn)]
      simp
    have happ : (π * s) (idxLast hn) = π (idx0 hn) := by
      simp [s, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [if_pos rfl, if_pos htab, hsgn, happ]
    push_cast
    ring
  · exact hne
  · intro π' _ hπ'
    apply if_neg
    intro heq
    rcases (tab0_eq_iff hn π π').mp heq.symm with rfl | rfl
    · exact hπ'.1 rfl
    · exact hπ'.2 rfl
  · intro h; exact absurd (Finset.mem_univ π) h
  · intro h; exact absurd (Finset.mem_univ (π * s)) h

private lemma phiMap_swap {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (tab : Tabloid n) :
    phiMap hn v (tab ∘ Equiv.swap i j) = - phiMap hn (v ∘ Equiv.swap i j) tab := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  change (∑ π : Equiv.Perm (Fin n),
    if tab0 hn π = tab ∘ s then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * v (π (idxLast hn))
    else 0) = - ∑ π : Equiv.Perm (Fin n),
    if tab0 hn π = tab then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * v (s (π (idxLast hn)))
    else 0
  rw [← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun π => ?_).symm
  have htab : tab0 hn (s * π) = tab ∘ s ↔ tab0 hn π = tab := by
    have hinv (k : Fin n) : (s * π).symm k = π.symm (s k) := by
      change (s * π)⁻¹ k = π⁻¹ (s k)
      rw [mul_inv_rev]; simp [s]
    constructor
    · intro h; funext k
      have hk := congrFun h (s k)
      dsimp [tab0] at hk ⊢
      rw [hinv] at hk
      simpa [s] using hk
    · intro h; funext k
      have hk := congrFun h (s k)
      dsimp [tab0] at hk ⊢
      rw [hinv]
      exact hk
  have hsgn : Equiv.Perm.sign (s * π) = -Equiv.Perm.sign π := by
    rw [map_mul, Equiv.Perm.sign_swap hij]; simp
  change (-if tab0 hn π = tab then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * v (s (π (idxLast hn))) else 0) =
    if tab0 hn (s * π) = tab ∘ s then (((Equiv.Perm.sign (s * π) : ℤˣ) : ℤ) : ℝ) * v ((s * π) (idxLast hn))
    else 0
  by_cases h : tab0 hn π = tab
  · rw [if_pos h, if_pos (htab.mpr h), hsgn]
    simp only [Equiv.Perm.mul_apply]
    push_cast
    ring
  · rw [if_neg h, if_neg (mt htab.mp h), neg_zero]

private lemma card_perm_two_points {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π => π (idxLast hn) = a ∧ π (idx0 hn) = b)).card = (n - 2).factorial := by
  classical
  let τ1 : Equiv.Perm (Fin n) := Equiv.swap (idxLast hn) a
  have h1L : τ1 (idxLast hn) = a := Equiv.swap_apply_left _ _
  have h10 : τ1 (idx0 hn) ≠ a := by
    rw [← h1L]; exact fun h => idx0_ne_idxLast hn (τ1.injective h)
  let τab : Equiv.Perm (Fin n) := τ1.trans (Equiv.swap (τ1 (idx0 hn)) b)
  have hτL : τab (idxLast hn) = a := by
    simp only [τab, Equiv.trans_apply, h1L]
    exact Equiv.swap_apply_of_ne_of_ne h10.symm hab
  have hτ0 : τab (idx0 hn) = b := by simp [τab]
  let S := {k : Fin n // k ≠ idxLast hn ∧ k ≠ idx0 hn}
  have hcardS : Fintype.card S = n - 2 := by
    have hsub : (Finset.univ.filter (fun k : Fin n => k ≠ idxLast hn ∧ k ≠ idx0 hn)) =
        (Finset.univ.erase (idxLast hn)).erase (idx0 hn) := by
      ext k; simp [and_comm]
    rw [Fintype.card_subtype, hsub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨idx0_ne_idxLast hn, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let e1 : {π : Equiv.Perm (Fin n) // π (idxLast hn) = a ∧ π (idx0 hn) = b} ≃
      {π : Equiv.Perm (Fin n) // π (idxLast hn) = idxLast hn ∧ π (idx0 hn) = idx0 hn} :=
    { toFun := fun ⟨π, hL, h0⟩ => ⟨τab.symm * π,
        by simp [Equiv.Perm.mul_apply, hL, ← hτL],
        by simp [Equiv.Perm.mul_apply, h0, ← hτ0]⟩
      invFun := fun ⟨π, hL, h0⟩ => ⟨τab * π,
        by simp [Equiv.Perm.mul_apply, hL, hτL],
        by simp [Equiv.Perm.mul_apply, h0, hτ0]⟩
      left_inv := fun ⟨π, _, _⟩ => by ext k; simp [Equiv.Perm.mul_apply]
      right_inv := fun ⟨π, _, _⟩ => by ext k; simp [Equiv.Perm.mul_apply] }
  let e2 : {π : Equiv.Perm (Fin n) // π (idxLast hn) = idxLast hn ∧ π (idx0 hn) = idx0 hn} ≃
      Equiv.Perm S :=
    { toFun := fun ⟨π, hL, h0⟩ =>
        { toFun := fun x => ⟨π x.1,
            fun h => x.2.1 (π.injective (h.trans hL.symm)),
            fun h => x.2.2 (π.injective (h.trans h0.symm))⟩
          invFun := fun x => ⟨π.symm x.1,
            fun h => x.2.1 (by simpa [hL] using congrArg π h),
            fun h => x.2.2 (by simpa [h0] using congrArg π h)⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (π.apply_symm_apply x.1) }
      invFun := fun σ =>
        ⟨{ toFun := fun k => if h : k ≠ idxLast hn ∧ k ≠ idx0 hn then (σ ⟨k, h⟩).1 else k
           invFun := fun k => if h : k ≠ idxLast hn ∧ k ≠ idx0 hn then (σ.symm ⟨k, h⟩).1 else k
           left_inv := fun k => by
             by_cases h : k ≠ idxLast hn ∧ k ≠ idx0 hn
             · simp [dif_pos h, (σ ⟨k, h⟩).2]
             · simp [dif_neg h]
           right_inv := fun k => by
             by_cases h : k ≠ idxLast hn ∧ k ≠ idx0 hn
             · simp [dif_pos h, (σ.symm ⟨k, h⟩).2]
             · simp [dif_neg h] },
         by simp, by simp⟩
      left_inv := fun ⟨π, hL, h0⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro k
        dsimp only [Equiv.coe_fn_mk]
        by_cases h : k ≠ idxLast hn ∧ k ≠ idx0 hn
        · rw [dif_pos h]
        · rw [dif_neg h]
          push Not at h
          by_cases hkL : k = idxLast hn
          · subst hkL; exact hL.symm
          · rw [h hkL, h0]
      right_inv := fun σ => by
        apply Equiv.ext; intro x
        apply Subtype.ext
        dsimp only [Equiv.coe_fn_mk]
        rw [dif_pos x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr (e1.trans e2), Fintype.card_perm, hcardS]

private lemma phiMap_inner {n : ℕ} (hn : 2 ≤ n) {u v : Fin n → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0) :
    ∑ tab : Tabloid n, phiMap hn u tab * phiMap hn v tab =
      (n : ℝ) * ((n - 2).factorial : ℝ) * ∑ k, u k * v k := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap (idx0 hn) (idxLast hn)
  have hne (π : Equiv.Perm (Fin n)) : π ≠ π * s := by
    intro h
    have h1 : s = 1 := by simpa using congrArg (fun g => π.symm * g) h.symm
    have h2 : s (idx0 hn) = idx0 hn := by rw [h1]; rfl
    simp [s, Equiv.swap_apply_left] at h2
    exact idx0_ne_idxLast hn h2.symm
  have hdouble : 2 * ∑ tab : Tabloid n, phiMap hn u tab * phiMap hn v tab =
      ∑ π : Equiv.Perm (Fin n),
        (u (π (idxLast hn)) - u (π (idx0 hn))) * (v (π (idxLast hn)) - v (π (idx0 hn))) := by
    have htab_eq (tab : Tabloid n) : 2 * (phiMap hn u tab * phiMap hn v tab) =
        ∑ π : Equiv.Perm (Fin n),
          if tab0 hn π = tab then phiMap hn u (tab0 hn π) * phiMap hn v (tab0 hn π) else 0 := by
      by_cases hex : ∃ π₀ : Equiv.Perm (Fin n), tab0 hn π₀ = tab
      · obtain ⟨π₀, rfl⟩ := hex
        rw [Finset.sum_eq_add π₀ (π₀ * s)]
        · have htab : tab0 hn (π₀ * s) = tab0 hn π₀ :=
            ((tab0_eq_iff hn π₀ (π₀ * s)).mpr (Or.inr rfl)).symm
          rw [if_pos rfl, if_pos htab, htab]; ring
        · exact hne π₀
        · intro π' _ hπ'
          apply if_neg; intro heq
          rcases (tab0_eq_iff hn π₀ π').mp heq.symm with rfl | rfl
          · exact hπ'.1 rfl
          · exact hπ'.2 rfl
        · intro h; exact absurd (Finset.mem_univ π₀) h
        · intro h; exact absurd (Finset.mem_univ (π₀ * s)) h
      · push Not at hex
        have hu0 : phiMap hn u tab = 0 := by
          change (∑ π : Equiv.Perm (Fin n),
            if tab0 hn π = tab then _ else 0) = 0
          exact Finset.sum_eq_zero fun π _ => if_neg (hex π)
        rw [hu0, zero_mul, mul_zero]
        exact (Finset.sum_eq_zero fun π _ => if_neg (hex π)).symm
    rw [Finset.mul_sum]
    simp_rw [htab_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro π _
    rw [Finset.sum_ite_eq Finset.univ (tab0 hn π), if_pos (Finset.mem_univ _),
      phiMap_tab0 hn u π, phiMap_tab0 hn v π]
    have hsq : ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    calc (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (u (π (idxLast hn)) - u (π (idx0 hn))) *
          ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (v (π (idxLast hn)) - v (π (idx0 hn))))
        = ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)) ^ 2 *
          ((u (π (idxLast hn)) - u (π (idx0 hn))) * (v (π (idxLast hn)) - v (π (idx0 hn)))) := by
            ring
      _ = (u (π (idxLast hn)) - u (π (idx0 hn))) * (v (π (idxLast hn)) - v (π (idx0 hn))) := by
            rw [hsq, one_mul]
  have hgroup : (∑ π : Equiv.Perm (Fin n),
        (u (π (idxLast hn)) - u (π (idx0 hn))) * (v (π (idxLast hn)) - v (π (idx0 hn)))) =
      ((n - 2).factorial : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (u a - u b) * (v a - v b) := by
    have hfib : (∑ π : Equiv.Perm (Fin n),
        (u (π (idxLast hn)) - u (π (idx0 hn))) * (v (π (idxLast hn)) - v (π (idx0 hn)))) =
      ∑ a : Fin n, ∑ b : Fin n,
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => π (idxLast hn) = a ∧ π (idx0 hn) = b),
          (u a - u b) * (v a - v b) := by
      simp_rw [Finset.sum_filter]
      conv_rhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π _
      rw [Finset.sum_eq_single (π (idxLast hn))]
      · rw [Finset.sum_eq_single (π (idx0 hn))]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => ha h.1.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp
    · rw [card_perm_two_points hn hab]
  have hexpand : ∑ a : Fin n, ∑ b : Fin n, (u a - u b) * (v a - v b) =
      2 * (n : ℝ) * ∑ k, u k * v k := by
    have hterm (a b : Fin n) : (u a - u b) * (v a - v b) =
        u a * v a - u a * v b - u b * v a + u b * v b := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      hu, hv, mul_zero, zero_mul, Finset.sum_const_zero]
    ring
  rw [hgroup, hexpand] at hdouble
  linarith

private lemma phiMap_const_zero {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    phiMap hn (fun _ => c) = 0 := by
  classical
  funext tab
  by_cases hex : ∃ π : Equiv.Perm (Fin n), tab0 hn π = tab
  · obtain ⟨π, rfl⟩ := hex
    rw [phiMap_tab0]; simp
  · push Not at hex
    change (∑ π : Equiv.Perm (Fin n), if tab0 hn π = tab then _ else 0) = 0
    exact Finset.sum_eq_zero fun π _ => if_neg (hex π)

private lemma hook_basic {n : ℕ} {τ : Rows n} (hτ : isPartition τ)
    {r : Fin n} (hr : τ r = 2) (hthin : ∀ k ≠ r, τ k ≤ 1) :
    2 ≤ n ∧ r.val = 0 := by
  have hn2 : 2 ≤ n := by
    have hle : τ r ≤ ∑ i, τ i :=
      Finset.single_le_sum (f := τ) (fun k _ => Nat.zero_le _) (Finset.mem_univ r)
    have hsum : ∑ i, τ i = n := hτ.2
    omega
  have hr0 : r.val = 0 := by
    by_contra hne
    have h0lt : (⟨0, by omega⟩ : Fin n) ≤ r := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hge : τ r ≤ τ ⟨0, by omega⟩ := hτ.1 h0lt
    have hne' : (⟨0, by omega⟩ : Fin n) ≠ r := by
      intro heq; exact hne (congrArg Fin.val heq).symm
    have hle1 := hthin ⟨0, by omega⟩ hne'
    omega
  exact ⟨hn2, hr0⟩

private lemma tau_shape {n : ℕ} {τ : Rows n} (hτ : isPartition τ) (hn : 2 ≤ n)
    (hτ0 : τ (idx0 hn) = 2) (hτ1 : ∀ k ≠ idx0 hn, τ k ≤ 1) :
    τ (idxLast hn) = 0 ∧ ∀ k : Fin n, k ≠ idx0 hn → k ≠ idxLast hn → τ k = 1 := by
  have hL0 : τ (idxLast hn) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ τ (idxLast hn) := Nat.pos_of_ne_zero hne
    have hall : ∀ k : Fin n, 1 ≤ τ k := fun k =>
      le_trans hge1 (hτ.1 (Fin.mk_le_mk.mpr (by omega)))
    have hsum := Finset.add_sum_erase Finset.univ τ (Finset.mem_univ (idx0 hn))
    have herase : n - 1 ≤ ∑ k ∈ Finset.univ.erase (idx0 hn), τ k := by
      calc n - 1 = (Finset.univ.erase (idx0 hn)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        _ = ∑ _k ∈ Finset.univ.erase (idx0 hn), 1 := by simp
        _ ≤ ∑ k ∈ Finset.univ.erase (idx0 hn), τ k :=
            Finset.sum_le_sum fun k _ => hall k
    have htot : ∑ k, τ k = n := hτ.2
    omega
  refine ⟨hL0, fun k hk0 hkL => ?_⟩
  let S : Finset (Fin n) := (Finset.univ.erase (idx0 hn)).erase (idxLast hn)
  have hmemL : idxLast hn ∈ Finset.univ.erase (idx0 hn) :=
    Finset.mem_erase.mpr ⟨(idx0_ne_idxLast hn).symm, Finset.mem_univ _⟩
  have hcardS : S.card = n - 2 := by
    rw [Finset.card_erase_of_mem hmemL, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsumS : ∑ j ∈ S, τ j = n - 2 := by
    have h1 := Finset.add_sum_erase Finset.univ τ (Finset.mem_univ (idx0 hn))
    have h2 := Finset.add_sum_erase (Finset.univ.erase (idx0 hn)) τ hmemL
    have htot : ∑ j, τ j = n := hτ.2
    change (∑ j ∈ (Finset.univ.erase (idx0 hn)).erase (idxLast hn), τ j) = n - 2
    omega
  have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkL, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩⟩
  have hle1 : τ k ≤ 1 := hτ1 k hk0
  have hge1 : 1 ≤ τ k := by
    by_contra hlt
    have hk0' : τ k = 0 := by omega
    have h3 := Finset.add_sum_erase S τ hkS
    have h4 : ∑ j ∈ S.erase k, τ j ≤ (S.erase k).card := by
      calc ∑ j ∈ S.erase k, τ j
          ≤ ∑ _j ∈ S.erase k, 1 := Finset.sum_le_sum fun j hj =>
            hτ1 j (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        _ = (S.erase k).card := by simp
    have hcard_er : (S.erase k).card = n - 3 := by
      rw [Finset.card_erase_of_mem hkS, hcardS]
      omega
    have hge3 : 3 ≤ n := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
      omega
    omega
  omega

private lemma specht_tau_subset_range_phiMap {n : ℕ} {τ : Rows n} (hτ : isPartition τ)
    (hn : 2 ≤ n) (hτ0 : τ (idx0 hn) = 2) (hτ1 : ∀ k ≠ idx0 hn, τ k ≤ 1)
    {x : Tabloid n → ℝ} (hx : x ∈ specht τ) :
    ∃ v : Fin n → ℝ, (∑ k, v k = 0) ∧ phiMap hn v = x := by
  classical
  obtain ⟨hL0, hmid⟩ := tau_shape hτ hn hτ0 hτ1
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | ∑ k, v k = 0}
      add_mem' := fun {u v} hu hv => by
        change ∑ k, (u k + v k) = 0
        rw [Finset.sum_add_distrib, hu, hv, add_zero]
      zero_mem' := by change ∑ _k : Fin n, (0 : ℝ) = 0; simp
      smul_mem' := fun c {v} hv => by
        change ∑ k, c * v k = 0
        rw [← Finset.mul_sum, hv, mul_zero] }
  have hsub : specht τ ≤ Submodule.map (phiMap hn) V := by
    unfold specht
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    let b0 : Boxes τ ≃ Fin n :=
      { toFun := fun z => if z.val.2.val = 1 then idxLast hn else z.val.1
        invFun := fun k =>
          if hk : k = idxLast hn then
            ⟨(idx0 hn, ⟨1, by omega⟩), by show 1 < τ (idx0 hn); omega⟩
          else
            ⟨(k, idx0 hn), by
              show 0 < τ k
              by_cases hk0 : k = idx0 hn
              · rw [hk0, hτ0]; omega
              · rw [hmid k hk0 hk]; omega⟩
        left_inv := fun ⟨(i, j), hij⟩ => by
          dsimp only
          by_cases hj1 : j.val = 1
          · rw [if_pos hj1, dif_pos rfl]
            have hi0 : i = idx0 hn := by
              by_contra hne
              have := hτ1 i hne
              have : 1 < τ i := by simpa [hj1] using hij
              omega
            apply Subtype.ext; apply Prod.ext
            · exact hi0.symm
            · exact Fin.ext hj1.symm
          · rw [if_neg hj1]
            have hiL : i ≠ idxLast hn := by
              intro h; rw [h, hL0] at hij; exact Nat.not_lt_zero _ hij
            rw [dif_neg hiL]
            have hj0 : j.val = 0 := by
              have hle2 : τ i ≤ 2 := by
                by_cases hi0 : i = idx0 hn
                · rw [hi0, hτ0]
                · exact le_trans (hτ1 i hi0) (by omega)
              have : j.val < τ i := hij
              omega
            apply Subtype.ext; apply Prod.ext
            · rfl
            · exact Fin.ext (by dsimp [idx0]; omega)
        right_inv := fun k => by
          by_cases hk : k = idxLast hn
          · simp [hk]
          · simp [dif_neg hk, idx0] }
    let σT : Equiv.Perm (Fin n) := b0.symm.trans T
    let u : Fin n := σT (idxLast hn)
    let sgn : ℝ := (((Equiv.Perm.sign σT : ℤˣ) : ℤ) : ℝ)
    let vT : Fin n → ℝ := fun k => sgn * ((if k = u then (1 : ℝ) else 0) - 1 / (n : ℝ))
    refine ⟨vT, ?_, ?_⟩
    · change ∑ k, vT k = 0
      simp only [vT, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
      ring
    · have hvT_eq : vT = sgn • (fun k => if k = u then (1 : ℝ) else 0) -
          (sgn / (n : ℝ)) • (fun _ => (1 : ℝ)) := by
        funext k; simp only [vT, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvT_eq, map_sub, map_smul, map_smul, phiMap_const_zero hn 1, smul_zero, sub_zero]
      funext tab
      change sgn * (∑ π : Equiv.Perm (Fin n),
        if tab0 hn π = tab then
          (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * (if π (idxLast hn) = u then (1 : ℝ) else 0)
        else 0) = polytabloid T tab
      unfold polytabloid
      rw [Finset.sum_filter, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulRight σT) _ _ fun g => ?_).symm
      have hrow_eq (k : Fin n) : (T.symm k).val.1 = row0 hn (σT.symm k) := by
        have h1 : T.symm k = b0.symm (σT.symm k) := by simp [σT]
        rw [h1]
        dsimp [b0, row0]
        split_ifs <;> rfl
      have hcol_iff (k : Fin n) : (T.symm k).val.2.val = 1 ↔ k = u := by
        have h1 : T.symm k = b0.symm (σT.symm k) := by simp [σT]
        rw [h1]
        dsimp [b0]
        by_cases hk : σT.symm k = idxLast hn
        · rw [dif_pos hk]
          have hku : k = u := by
            dsimp [u]; rw [← hk, Equiv.apply_symm_apply]
          simp [hku]
        · rw [dif_neg hk]
          have hku : k ≠ u := by
            intro h; apply hk; dsimp [u] at h; rw [h, Equiv.symm_apply_apply]
          simp [idx0, hku]
      have hcol_all : (∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2) ↔
          (g * σT) (idxLast hn) = u := by
        constructor
        · intro h
          have hu := h u
          have h1 : (T.symm u).val.2.val = 1 := (hcol_iff u).mpr rfl
          have h2 : (T.symm (g u)).val.2.val = 1 := by rw [hu]; exact h1
          exact (hcol_iff (g u)).mp h2
        · intro hgu i
          have hgu' : g u = u := hgu
          apply Fin.ext
          by_cases hiu : i = u
          · subst hiu; rw [hgu']
          · have hgiu : g i ≠ u := by rw [← hgu']; exact fun h => hiu (g.injective h)
            have h1 : (T.symm i).val.2.val ≠ 1 := mt (hcol_iff i).mp hiu
            have h2 : (T.symm (g i)).val.2.val ≠ 1 := mt (hcol_iff (g i)).mp hgiu
            have hlt1 : (T.symm i).val.2.val < 2 := by
              have hp := (T.symm i).property
              have hle2 : τ (T.symm i).val.1 ≤ 2 := by
                by_cases h0 : (T.symm i).val.1 = idx0 hn
                · rw [h0, hτ0]
                · exact le_trans (hτ1 _ h0) (by omega)
              omega
            have hlt2 : (T.symm (g i)).val.2.val < 2 := by
              have hp := (T.symm (g i)).property
              have hle2 : τ (T.symm (g i)).val.1 ≤ 2 := by
                by_cases h0 : (T.symm (g i)).val.1 = idx0 hn
                · rw [h0, hτ0]
                · exact le_trans (hτ1 _ h0) (by omega)
              omega
            omega
      have htab_iff : (tab = fun i => (T.symm (g.symm i)).val.1) ↔ tab0 hn (g * σT) = tab := by
        have hfun : (fun i => (T.symm (g.symm i)).val.1) = tab0 hn (g * σT) := by
          funext i
          rw [hrow_eq]
          change row0 hn (σT.symm (g.symm i)) = row0 hn ((g * σT)⁻¹ i)
          rw [mul_inv_rev]
          rfl
        rw [hfun, eq_comm]
      have hsgn_sq : sgn * sgn = 1 := by
        dsimp [sgn]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σT) with h | h <;> simp [h]
      have hsgn_mul : sgn * (((Equiv.Perm.sign (g * σT) : ℤˣ) : ℤ) : ℝ) =
          (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) := by
        rw [map_mul]
        push_cast
        have : sgn * ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * sgn) =
            (sgn * sgn) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) := by ring
        change sgn * ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * sgn) = _
        rw [this, hsgn_sq, one_mul]
      change (if ∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2 then
        if tab = fun i => (T.symm (g.symm i)).val.1 then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0
        else 0) =
        sgn * (if tab0 hn (g * σT) = tab then
          (((Equiv.Perm.sign (g * σT) : ℤˣ) : ℤ) : ℝ) *
            (if (g * σT) (idxLast hn) = u then (1 : ℝ) else 0)
          else 0)
      by_cases hc : ∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2
      · rw [if_pos hc, if_pos (hcol_all.mp hc)]
        by_cases ht : tab = fun i => (T.symm (g.symm i)).val.1
        · rw [if_pos ht, if_pos (htab_iff.mp ht), mul_one, hsgn_mul]
        · rw [if_neg ht, if_neg (mt htab_iff.mpr ht), mul_zero]
      · rw [if_neg hc, if_neg (mt hcol_all.mpr hc)]
        split_ifs <;> simp
  obtain ⟨v, hv, hxv⟩ := hsub hx
  exact ⟨v, hv, hxv⟩

private lemma opp_sign_ineq {a b Sp Sn : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSp : a ^ 2 ≤ Sp) (hSn : b ^ 2 ≤ Sn) :
    3 * (a + b) ^ 2 ≤
      (Sp + Sn) * (2 + a ^ 2 / Sp + b ^ 2 / Sn + 2 * (a ^ 2 * b ^ 2 / (Sp * Sn))) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hSp0 : 0 < Sp := lt_of_lt_of_le ha2 hSp
  have hSn0 : 0 < Sn := lt_of_lt_of_le hb2 hSn
  let u : ℝ := Sp / a ^ 2
  let t : ℝ := Sn / b ^ 2
  have hu : 1 ≤ u := (one_le_div ha2).mpr hSp
  have ht : 1 ≤ t := (one_le_div hb2).mpr hSn
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let A : ℝ := 2 * u - 2 + (u + 2) / t
  let B : ℝ := 2 * t - 2 + (t + 2) / u
  have hA0 : 0 < A := by
    have h1 : 0 ≤ 2 * u - 2 := by linarith
    have h2 : 0 < (u + 2) / t := div_pos (by linarith) ht0
    linarith
  have hAB : 9 ≤ A * B := by
    have hnum : 9 * (u * t) ≤ (2 * (u - 1) * t + (u + 2)) * (2 * (t - 1) * u + (t + 2)) := by
      have hs : 0 ≤ u - 1 := by linarith
      have hr : 0 ≤ t - 1 := by linarith
      have hdiff : (2 * (u - 1) * t + (u + 2)) * (2 * (t - 1) * u + (t + 2)) - 9 * (u * t) =
          12 * (u - 1) * (t - 1) + 6 * (u - 1) ^ 2 * (t - 1) +
          6 * (u - 1) * (t - 1) ^ 2 + 4 * (u - 1) ^ 2 * (t - 1) ^ 2 := by ring
      nlinarith [mul_nonneg hs hr, mul_nonneg (sq_nonneg (u - 1)) hr,
        mul_nonneg hs (sq_nonneg (t - 1)), mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (t - 1))]
    have hABeq : A * B =
        ((2 * (u - 1) * t + (u + 2)) * (2 * (t - 1) * u + (t + 2))) / (u * t) := by
      dsimp only [A, B]
      field_simp [hu0.ne', ht0.ne']
    rw [hABeq, le_div_iff₀ (mul_pos hu0 ht0)]
    exact hnum
  have hquad : 0 ≤ a ^ 2 * A + b ^ 2 * B - 6 * a * b := by
    have hmul : 0 ≤ A * (a ^ 2 * A + b ^ 2 * B - 6 * a * b) := by
      have hident : A * (a ^ 2 * A + b ^ 2 * B - 6 * a * b) =
          (a * A - 3 * b) ^ 2 + b ^ 2 * (A * B - 9) := by ring
      rw [hident]
      nlinarith [sq_nonneg (a * A - 3 * b), sq_nonneg b]
    nlinarith
  have hSp_eq : Sp = u * a ^ 2 := by dsimp only [u]; field_simp [ha2.ne']
  have hSn_eq : Sn = t * b ^ 2 := by dsimp only [t]; field_simp [hb2.ne']
  have hdiff : (Sp + Sn) * (2 + a ^ 2 / Sp + b ^ 2 / Sn + 2 * (a ^ 2 * b ^ 2 / (Sp * Sn))) -
      3 * (a + b) ^ 2 = a ^ 2 * A + b ^ 2 * B - 6 * a * b := by
    rw [hSp_eq, hSn_eq]
    dsimp only [A, B]
    field_simp [ha2.ne', hb2.ne', hu0.ne', ht0.ne']
    ring
  linarith

private lemma pair_weight_edge_ineq {n : ℕ} {v : Fin n → ℝ} {Sp Sn : ℝ}
    (hSp_pos : 0 < Sp) (hSn_pos : 0 < Sn)
    (hSp_def : Sp = ∑ k ∈ Finset.univ.filter (fun k => 0 < v k), v k ^ 2)
    (hSn_def : Sn = ∑ k ∈ Finset.univ.filter (fun k => v k < 0), v k ^ 2)
    {μ : Fin n → Fin n → ℝ}
    (hμ_def : ∀ a b, μ a b = if v a * v b < 0 then v a ^ 2 * v b ^ 2 / (Sp * Sn) else 0)
    (hμ_row : ∀ i, ∑ k, μ i k =
      if 0 < v i then v i ^ 2 / Sp else if v i < 0 then v i ^ 2 / Sn else 0)
    {i j : Fin n} (hij : i < j) :
    3 * (v i - v j) ^ 2 ≤
      (Sp + Sn) * (2 + (∑ k, μ i k) + (∑ k, μ j k) + 2 * μ i j) := by
  classical
  have hμ_nn (a b : Fin n) : 0 ≤ μ a b := by
    rw [hμ_def]
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos hSp_pos hSn_pos).le
    · exact le_rfl
  have hle_Sp {k : Fin n} (hk : 0 < v k) : v k ^ 2 ≤ Sp := by
    rw [hSp_def]
    exact Finset.single_le_sum (f := fun m => v m ^ 2) (fun m _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hle_Sn {k : Fin n} (hk : v k < 0) : v k ^ 2 ≤ Sn := by
    rw [hSn_def]
    exact Finset.single_le_sum (f := fun m => v m ^ 2) (fun m _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hpair_Sp (hi : 0 ≤ v i) (hj : 0 ≤ v j) : v i ^ 2 + v j ^ 2 ≤ Sp := by
    rcases eq_or_lt_of_le hi with hi0 | hip
    · rcases eq_or_lt_of_le hj with hj0 | hjp
      · rw [← hi0, ← hj0]; nlinarith
      · rw [← hi0]; nlinarith [hle_Sp hjp]
    · rcases eq_or_lt_of_le hj with hj0 | hjp
      · rw [← hj0]; nlinarith [hle_Sp hip]
      · have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => 0 < v k) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hip, hjp]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg (v k)
        rw [Finset.sum_pair hij.ne, ← hSp_def] at hle
        exact hle
  have hpair_Sn (hi : v i ≤ 0) (hj : v j ≤ 0) : v i ^ 2 + v j ^ 2 ≤ Sn := by
    rcases eq_or_lt_of_le hi with hi0 | hin
    · rcases eq_or_lt_of_le hj with hj0 | hjn
      · rw [hi0, hj0]; nlinarith
      · rw [hi0]; nlinarith [hle_Sn hjn]
    · rcases eq_or_lt_of_le hj with hj0 | hjn
      · rw [hj0]; nlinarith [hle_Sn hin]
      · have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => v k < 0) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [hin, hjn]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg (v k)
        rw [Finset.sum_pair hij.ne, ← hSn_def] at hle
        exact hle
  by_cases hi : 0 < v i
  · by_cases hj : v j < 0
    · rw [hμ_row i, if_pos hi, hμ_row j, if_neg (not_lt.mpr hj.le), if_pos hj]
      have hneg : v i * v j < 0 := mul_neg_of_pos_of_neg hi hj
      have hμij : μ i j = v i ^ 2 * (-v j) ^ 2 / (Sp * Sn) := by
        rw [hμ_def, if_pos hneg]; ring
      rw [hμij]
      have h1 : (v i - v j) ^ 2 = (v i + (-v j)) ^ 2 := by ring
      have h2 : v j ^ 2 = (-v j) ^ 2 := by ring
      rw [h1, h2]
      exact opp_sign_ineq hi (neg_pos.mpr hj) (hle_Sp hi) (by simpa [← h2] using hle_Sn hj)
    · push Not at hj
      have hsum_row : ∑ k, μ i k + ∑ k, μ j k = (v i ^ 2 + v j ^ 2) / Sp := by
        rw [hμ_row i, if_pos hi, hμ_row j]
        rcases eq_or_lt_of_le hj with hj0 | hjp
        · rw [← hj0]; simp
        · rw [if_pos hjp]; ring
      have hle := hpair_Sp hi.le hj
      have h1 : (v i - v j) ^ 2 ≤ v i ^ 2 + v j ^ 2 := by nlinarith
      have h2 : v i ^ 2 + v j ^ 2 ≤ (Sp + Sn) * ((v i ^ 2 + v j ^ 2) / Sp) := by
        have hdiv : 1 ≤ (Sp + Sn) / Sp := by rw [one_le_div hSp_pos]; linarith
        calc v i ^ 2 + v j ^ 2 = 1 * (v i ^ 2 + v j ^ 2) := (one_mul _).symm
          _ ≤ ((Sp + Sn) / Sp) * (v i ^ 2 + v j ^ 2) :=
              mul_le_mul_of_nonneg_right hdiv (by nlinarith)
          _ = (Sp + Sn) * ((v i ^ 2 + v j ^ 2) / Sp) := by ring
      nlinarith [hμ_nn i j]
  · push Not at hi
    by_cases hj : 0 < v j
    · by_cases hin : v i < 0
      · rw [hμ_row i, if_neg (not_lt.mpr hin.le), if_pos hin, hμ_row j, if_pos hj]
        have hneg : v i * v j < 0 := mul_neg_of_neg_of_pos hin hj
        have hμij : μ i j = v j ^ 2 * (-v i) ^ 2 / (Sp * Sn) := by
          rw [hμ_def, if_pos hneg]; ring
        rw [hμij]
        have h1 : (v i - v j) ^ 2 = (v j + (-v i)) ^ 2 := by ring
        have h2 : v i ^ 2 = (-v i) ^ 2 := by ring
        rw [h1, h2]
        have hineq := opp_sign_ineq hj (neg_pos.mpr hin) (hle_Sp hj)
          (by simpa [← h2] using hle_Sn hin)
        linarith
      · have hi0 : v i = 0 := by linarith
        rw [hi0, hμ_row j, if_pos hj]
        have hle := hle_Sp hj
        have h2 : v j ^ 2 ≤ (Sp + Sn) * (v j ^ 2 / Sp) := by
          have hdiv : 1 ≤ (Sp + Sn) / Sp := by rw [one_le_div hSp_pos]; linarith
          calc v j ^ 2 = 1 * v j ^ 2 := (one_mul _).symm
            _ ≤ ((Sp + Sn) / Sp) * v j ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
            _ = (Sp + Sn) * (v j ^ 2 / Sp) := by ring
        have hrowi : 0 ≤ ∑ k, μ i k := Finset.sum_nonneg fun k _ => hμ_nn i k
        nlinarith [hμ_nn i j]
    · push Not at hj
      have hsum_row : ∑ k, μ i k + ∑ k, μ j k = (v i ^ 2 + v j ^ 2) / Sn := by
        rw [hμ_row i, hμ_row j]
        rcases eq_or_lt_of_le hi with hi0 | hin
        · rcases eq_or_lt_of_le hj with hj0 | hjn
          · rw [hi0, hj0]; simp
          · rw [hi0, if_neg (by linarith), if_neg (by linarith),
              if_neg (not_lt.mpr hjn.le), if_pos hjn]; simp
        · rcases eq_or_lt_of_le hj with hj0 | hjn
          · rw [hj0, if_neg (not_lt.mpr hin.le), if_pos hin,
              if_neg (by linarith), if_neg (by linarith)]; simp
          · rw [if_neg (not_lt.mpr hin.le), if_pos hin,
              if_neg (not_lt.mpr hjn.le), if_pos hjn]; ring
      have hle := hpair_Sn hi hj
      have h1 : (v i - v j) ^ 2 ≤ v i ^ 2 + v j ^ 2 := by nlinarith
      have h2 : v i ^ 2 + v j ^ 2 ≤ (Sp + Sn) * ((v i ^ 2 + v j ^ 2) / Sn) := by
        have hdiv : 1 ≤ (Sp + Sn) / Sn := by rw [one_le_div hSn_pos]; linarith
        calc v i ^ 2 + v j ^ 2 = 1 * (v i ^ 2 + v j ^ 2) := (one_mul _).symm
          _ ≤ ((Sp + Sn) / Sn) * (v i ^ 2 + v j ^ 2) :=
              mul_le_mul_of_nonneg_right hdiv (by nlinarith)
          _ = (Sp + Sn) * ((v i ^ 2 + v j ^ 2) / Sn) := by ring
      nlinarith [hμ_nn i j]

private lemma pair_weight_bound {n : ℕ} {v : Fin n → ℝ}
    (hsum : ∑ k, v k = 0) (hnorm : 0 < ∑ k, v k ^ 2)
    {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j)
    {D : Fin n → Fin n → ℝ}
    (hD : ∀ a b, D a b = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
       else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4))
    {p q : Fin n} (hmin : ∀ a b : Fin n, a < b → D p q ≤ D a b) :
    D p q ≤ 3 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      w i j * (2 - (v i - v j) ^ 2 / ∑ k, v k ^ 2) := by
  classical
  let Sp : ℝ := ∑ k ∈ Finset.univ.filter (fun k => 0 < v k), v k ^ 2
  let Sn : ℝ := ∑ k ∈ Finset.univ.filter (fun k => v k < 0), v k ^ 2
  have hSp_pos : 0 < Sp := by
    by_contra hle
    push Not at hle
    have hall : ∀ k : Fin n, v k ≤ 0 := by
      intro k; by_contra hk; push Not at hk
      have hmem : k ∈ Finset.univ.filter (fun k => 0 < v k) := by simp [hk]
      have hpos : 0 < Sp := Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, hmem, sq_pos_of_pos hk⟩
      linarith
    have hzero : ∀ k : Fin n, v k = 0 := by
      intro k
      have hle0 := hall k
      have hsum_neg : ∑ j : Fin n, (-v j) = 0 := by
        rw [Finset.sum_neg_distrib, hsum, neg_zero]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ -v j := fun j _ => by linarith [hall j]
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_neg k (Finset.mem_univ k)
      linarith
    have : ∑ k, v k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [hzero k]
    linarith
  have hSn_pos : 0 < Sn := by
    by_contra hle
    push Not at hle
    have hall : ∀ k : Fin n, 0 ≤ v k := by
      intro k; by_contra hk; push Not at hk
      have hmem : k ∈ Finset.univ.filter (fun k => v k < 0) := by simp [hk]
      have hpos : 0 < Sn := Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, hmem, sq_pos_of_neg hk⟩
      linarith
    have hzero : ∀ k : Fin n, v k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall j).mp hsum k (Finset.mem_univ k)
    have : ∑ k, v k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [hzero k]
    linarith
  have hSpSn : Sp + Sn = ∑ k, v k ^ 2 := by
    dsimp only [Sp, Sn]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rcases lt_trichotomy (v k) 0 with h | h | h
    · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    · rw [h]; simp
    · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
  let μ (a b : Fin n) : ℝ := if v a * v b < 0 then v a ^ 2 * v b ^ 2 / (Sp * Sn) else 0
  have hμ_nn (a b : Fin n) : 0 ≤ μ a b := by
    dsimp only [μ]
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos hSp_pos hSn_pos).le
    · exact le_rfl
  have hμ_symm (a b : Fin n) : μ a b = μ b a := by
    dsimp only [μ]; rw [mul_comm (v a) (v b), mul_comm (v a ^ 2) (v b ^ 2)]
  have hμ_diag (a : Fin n) : μ a a = 0 := by
    dsimp only [μ]; rw [if_neg (not_lt.mpr (mul_self_nonneg (v a)))]
  have hμ_row (i : Fin n) : ∑ k, μ i k =
      if 0 < v i then v i ^ 2 / Sp else if v i < 0 then v i ^ 2 / Sn else 0 := by
    rcases lt_trichotomy (v i) 0 with hi | hi | hi
    · rw [if_neg (not_lt.mpr hi.le), if_pos hi]
      have heq : ∑ k, μ i k = ∑ k ∈ Finset.univ.filter (fun k => 0 < v k),
          v i ^ 2 * v k ^ 2 / (Sp * Sn) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        dsimp only [μ]
        have hiff : v i * v k < 0 ↔ 0 < v k := by
          constructor
          · intro h; nlinarith
          · intro h; exact mul_neg_of_neg_of_pos hi h
        simp [hiff]
      rw [heq]
      have hfact : ∑ k ∈ Finset.univ.filter (fun k => 0 < v k), v i ^ 2 * v k ^ 2 / (Sp * Sn) =
          (v i ^ 2 / (Sp * Sn)) * Sp := by
        calc ∑ k ∈ Finset.univ.filter (fun k => 0 < v k), v i ^ 2 * v k ^ 2 / (Sp * Sn)
            = ∑ k ∈ Finset.univ.filter (fun k => 0 < v k), (v i ^ 2 / (Sp * Sn)) * v k ^ 2 :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = (v i ^ 2 / (Sp * Sn)) * Sp := (Finset.mul_sum _ _ _).symm
      rw [hfact]
      field_simp [hSp_pos.ne', hSn_pos.ne']
    · rw [if_neg (by linarith), if_neg (by linarith)]
      exact Finset.sum_eq_zero fun k _ => by dsimp only [μ]; rw [hi, zero_mul]; simp
    · rw [if_pos hi]
      have heq : ∑ k, μ i k = ∑ k ∈ Finset.univ.filter (fun k => v k < 0),
          v i ^ 2 * v k ^ 2 / (Sp * Sn) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        dsimp only [μ]
        have hiff : v i * v k < 0 ↔ v k < 0 := by
          constructor
          · intro h; nlinarith
          · intro h; exact mul_neg_of_pos_of_neg hi h
        simp [hiff]
      rw [heq]
      have hfact : ∑ k ∈ Finset.univ.filter (fun k => v k < 0), v i ^ 2 * v k ^ 2 / (Sp * Sn) =
          (v i ^ 2 / (Sp * Sn)) * Sn := by
        calc ∑ k ∈ Finset.univ.filter (fun k => v k < 0), v i ^ 2 * v k ^ 2 / (Sp * Sn)
            = ∑ k ∈ Finset.univ.filter (fun k => v k < 0), (v i ^ 2 / (Sp * Sn)) * v k ^ 2 :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = (v i ^ 2 / (Sp * Sn)) * Sn := (Finset.mul_sum _ _ _).symm
      rw [hfact]
      field_simp [hSp_pos.ne', hSn_pos.ne']
  have hμ_total : ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b = 1 := by
    have hsum_all : ∑ a : Fin n, ∑ b : Fin n, μ a b = 2 := by
      simp_rw [hμ_row]
      have hsplit : ∑ a : Fin n, (if 0 < v a then v a ^ 2 / Sp else if v a < 0 then v a ^ 2 / Sn else 0) =
          (∑ a ∈ Finset.univ.filter (fun a => 0 < v a), v a ^ 2 / Sp) +
          (∑ a ∈ Finset.univ.filter (fun a => v a < 0), v a ^ 2 / Sn) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        rcases lt_trichotomy (v a) 0 with h | h | h
        · simp only [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
        · rw [h]; simp
        · simp only [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      rw [hsplit, ← Finset.sum_div, ← Finset.sum_div]
      change Sp / Sp + Sn / Sn = 2
      rw [div_self hSp_pos.ne', div_self hSn_pos.ne']
      norm_num
    have hdouble : 2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b =
        ∑ a : Fin n, ∑ b : Fin n, μ a b := by
      have hlt_gt : ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b =
          ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b < a), μ a b := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [hμ_symm]
      calc 2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b
          = (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b) +
            (∑ a, ∑ b ∈ Finset.univ.filter (fun b => b < a), μ a b) := by linarith
        _ = ∑ a, ∑ b, ((if a < b then μ a b else 0) + (if b < a then μ a b else 0)) := by
            simp_rw [Finset.sum_filter, Finset.sum_add_distrib]
        _ = ∑ a, ∑ b, μ a b := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rcases lt_trichotomy a b with h | rfl | h
            · simp [h, not_lt.mpr h.le]
            · simp [hμ_diag]
            · simp [h, not_lt.mpr h.le]
    linarith
  have havg : D p q ≤ ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b := by
    calc D p q = (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b) * D p q := by
          rw [hμ_total, one_mul]
      _ = ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D p q := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b hb
          exact mul_le_mul_of_nonneg_left (hmin a b (Finset.mem_filter.mp hb).2) (hμ_nn a b)
  have hswap : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
        (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b *
          (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
           else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)) := by
    let c (a b i j : Fin n) : ℝ :=
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
      else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4
    have hL : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b) =
        ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
          (if e.1 < e.2 then if f.1 < f.2 then μ e.1 e.2 * w f.1 f.2 * c e.1 e.2 f.1 f.2 else 0 else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : a < b
      · simp only [if_pos hab, hD a b, Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        by_cases hij : i < j
        · simp only [if_pos hij, c]; ring
        · simp only [if_neg hij]
      · simp only [if_neg hab, Finset.sum_const_zero]
    have hR : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
          (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * c a b i j)) =
        ∑ f : Fin n × Fin n, ∑ e : Fin n × Fin n,
          (if e.1 < e.2 then if f.1 < f.2 then μ e.1 e.2 * w f.1 f.2 * c e.1 e.2 f.1 f.2 else 0 else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i < j
      · simp only [if_pos hij, Finset.mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hab : a < b
        · simp only [if_pos hab]; ring
        · simp only [if_neg hab]
      · simp only [if_neg hij]
        exact (Finset.sum_eq_zero fun e _ => by split_ifs <;> rfl).symm
    change (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
        (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * c a b i j)
    rw [hL, hR, Finset.sum_comm]
  have hedge (i j : Fin n) (hij : i < j) :
      (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b *
        (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
         else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)) ≤
      3 * (2 - (v i - v j) ^ 2 / ∑ k, v k ^ 2) := by
    have hcoeff (a b : Fin n) (hab : a < b) :
        (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
         else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4) =
        4 - (if a = i ∨ b = i then (1 : ℝ) else 0) -
          (if a = j ∨ b = j then (1 : ℝ) else 0) -
          2 * (if a = i ∧ b = j then (1 : ℝ) else 0) := by
      have hne_ij : i ≠ j := hij.ne
      have hne_ab : a ≠ b := hab.ne
      by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩; simp; norm_num
      · have hnot : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h1 ⟨rfl, rfl⟩
          · exact lt_asymm hij hab
        rw [if_neg hnot, if_neg h1]
        by_cases hiab : a = i ∨ b = i
        · have hjab : ¬(a = j ∨ b = j) := by
            rintro (rfl | rfl)
            · rcases hiab with rfl | rfl
              · exact hne_ij rfl
              · exact lt_asymm hij hab
            · rcases hiab with rfl | rfl
              · exact h1 ⟨rfl, rfl⟩
              · exact hne_ij rfl
          have hor : i = a ∨ i = b ∨ j = a ∨ j = b := by tauto
          rw [if_pos hor, if_pos hiab, if_neg hjab]; ring
        · by_cases hjab : a = j ∨ b = j
          · have hor : i = a ∨ i = b ∨ j = a ∨ j = b := by tauto
            rw [if_pos hor, if_neg hiab, if_pos hjab]; ring
          · have hor : ¬(i = a ∨ i = b ∨ j = a ∨ j = b) := by tauto
            rw [if_neg hor, if_neg hiab, if_neg hjab]; ring
    have hmarg (x : Fin n) :
        ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          μ a b * (if a = x ∨ b = x then (1 : ℝ) else 0) = ∑ k, μ x k := by
      have h1 : ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
            μ a b * (if a = x ∨ b = x then (1 : ℝ) else 0) =
          (∑ b ∈ Finset.univ.filter (fun b => x < b), μ x b) +
          (∑ a ∈ Finset.univ.filter (fun a => a < x), μ a x) := by
        simp_rw [Finset.sum_filter]
        have hsplit (a b : Fin n) :
            (if a < b then μ a b * (if a = x ∨ b = x then (1 : ℝ) else 0) else 0) =
            (if a = x ∧ x < b then μ x b else 0) + (if b = x ∧ a < x then μ a x else 0) := by
          by_cases hab : a < b
          · rw [if_pos hab]
            by_cases hax : a = x
            · subst hax
              have hbx : b ≠ a := hab.ne'
              simp [hab, hbx]
            · by_cases hbx : b = x
              · subst hbx; simp [hab, hax]
              · simp [hax, hbx]
          · rw [if_neg hab]
            have h1' : ¬(a = x ∧ x < b) := by rintro ⟨rfl, h⟩; exact hab h
            have h2' : ¬(b = x ∧ a < x) := by rintro ⟨rfl, h⟩; exact hab h
            rw [if_neg h1', if_neg h2', add_zero]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single x]
          · apply Finset.sum_congr rfl; intro b _; simp
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => if_neg (by tauto)
          · intro h; exact absurd (Finset.mem_univ x) h
        · apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; rw [if_neg (by tauto)]
          · intro h; exact absurd (Finset.mem_univ x) h
      rw [h1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rcases lt_trichotomy x k with h | rfl | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · simp [hμ_diag]
      · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add, hμ_symm]
    have hpair :
        ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          μ a b * (if a = i ∧ b = j then (1 : ℝ) else 0) = μ i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hij]
        · intro b _ hb
          have hnot : ¬(i = i ∧ b = j) := fun h => hb h.2
          rw [if_neg hnot, mul_zero, ite_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by
          have hnot : ¬(a = i ∧ b = j) := fun h => ha h.1
          rw [if_neg hnot, mul_zero, ite_self]
      · intro h; exact absurd (Finset.mem_univ i) h
    have heval :
        (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b *
          (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
           else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)) =
        4 - (∑ k, μ i k) - (∑ k, μ j k) - 2 * μ i j := by
      have hcongr : (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b *
          (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
           else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)) =
          ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
            (4 * μ a b - μ a b * (if a = i ∨ b = i then (1 : ℝ) else 0) -
             μ a b * (if a = j ∨ b = j then (1 : ℝ) else 0) -
             2 * (μ a b * (if a = i ∧ b = j then (1 : ℝ) else 0))) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b hb
        rw [hcoeff a b (Finset.mem_filter.mp hb).2]; ring
      rw [hcongr]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hμ_total, hmarg i, hmarg j, hpair]
      ring
    rw [heval, ← hSpSn]
    have hkey : 3 * (v i - v j) ^ 2 ≤
        (Sp + Sn) * (2 + (∑ k, μ i k) + (∑ k, μ j k) + 2 * μ i j) :=
      pair_weight_edge_ineq hSp_pos hSn_pos rfl rfl (fun _ _ => rfl) hμ_row hij
    have hdiv : 3 * ((v i - v j) ^ 2 / (Sp + Sn)) ≤
        2 + (∑ k, μ i k) + (∑ k, μ j k) + 2 * μ i j := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  calc D p q
      ≤ ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b * D a b := havg
    _ = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
          (∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), μ a b *
            (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
             else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)) := hswap
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (3 * (2 - (v i - v j) ^ 2 / ∑ k, v k ^ 2)) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left (hedge i j (Finset.mem_filter.mp hj).2)
          (hw i j (Finset.mem_filter.mp hj).2)
    _ = 3 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (2 - (v i - v j) ^ 2 / ∑ k, v k ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring

private lemma lower_bound_tau {n : ℕ} {τ : Rows n} (hτ : isPartition τ) (hn : 2 ≤ n)
    (hτ0 : τ (idx0 hn) = 2) (hτ1 : ∀ k ≠ idx0 hn, τ k ≤ 1)
    {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j)
    {D : Fin n → Fin n → ℝ}
    (hD : ∀ a b, D a b = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
       else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4))
    {p q : Fin n} (hmin : ∀ a b : Fin n, a < b → D p q ≤ D a b) :
    D p q ≤ 3 * minEigenvalue τ w := by
  classical
  have hne : {r | ∃ x ∈ specht τ, x ≠ 0 ∧
      r = energy w x / (∑ tab : Tabloid n, (x tab) ^ 2)}.Nonempty := by
    obtain ⟨x, hx, hxn, _⟩ := exists_swap_invariant_specht hτ hn (by simpa [idx0] using hτ0.ge)
      (idx0_ne_idxLast hn)
    exact ⟨_, x, hx, hxn, rfl⟩
  have hdiv : D p q / 3 ≤ minEigenvalue τ w := by
    unfold minEigenvalue
    apply le_csInf hne
    rintro _ ⟨x, hx, hxn, rfl⟩
    obtain ⟨v, hvsum, rfl⟩ := specht_tau_subset_range_phiMap hτ hn hτ0 hτ1 hx
    let C : ℝ := (n : ℝ) * ((n - 2).factorial : ℝ)
    have hCpos : 0 < C := mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hmass : ∑ tab : Tabloid n, (phiMap hn v tab) ^ 2 = C * ∑ k, v k ^ 2 := by
      have h1 := phiMap_inner hn hvsum hvsum
      simpa only [sq] using h1
    have hvnorm : 0 < ∑ k, v k ^ 2 := by
      have hm := mass_pos hxn
      rw [hmass] at hm
      nlinarith
    have henergy_eq : energy w (phiMap hn v) / ∑ tab : Tabloid n, (phiMap hn v tab) ^ 2 =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (2 - (v i - v j) ^ 2 / ∑ k, v k ^ 2) := by
      rw [hmass]
      unfold energy
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j hj
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
      have hvswap_sum : ∑ k, (v ∘ Equiv.swap i j) k = 0 := by
        simpa [Function.comp] using (Equiv.sum_comp (Equiv.swap i j) v).trans hvsum
      have hterm : ∑ tab : Tabloid n,
          phiMap hn v tab * (phiMap hn v tab - phiMap hn v (tab ∘ Equiv.swap i j)) =
          C * (2 * ∑ k, v k ^ 2 - (v i - v j) ^ 2) := by
        have hrew : ∑ tab : Tabloid n,
            phiMap hn v tab * (phiMap hn v tab - phiMap hn v (tab ∘ Equiv.swap i j)) =
            (∑ tab, phiMap hn v tab * phiMap hn v tab) +
            (∑ tab, phiMap hn v tab * phiMap hn (v ∘ Equiv.swap i j) tab) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro tab _
          rw [phiMap_swap hn v hij tab]
          ring
        rw [hrew, phiMap_inner hn hvsum hvsum, phiMap_inner hn hvsum hvswap_sum, ← mul_add]
        congr 1
        have hdot : ∑ k : Fin n, v k * (v ∘ Equiv.swap i j) k =
            (∑ k, v k ^ 2) - (v i - v j) ^ 2 := by
          have hsub : ∑ k : Fin n, (v k ^ 2 - v k * v (Equiv.swap i j k)) = (v i - v j) ^ 2 := by
            rw [Finset.sum_eq_add i j]
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
            · exact hij
            · intro k _ hk
              rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]; ring
            · intro h; exact absurd (Finset.mem_univ i) h
            · intro h; exact absurd (Finset.mem_univ j) h
          simp only [Function.comp_apply]
          rw [Finset.sum_sub_distrib] at hsub
          linarith
        have hsq : ∑ k, v k * v k = ∑ k, v k ^ 2 := by simp_rw [sq]
        rw [hsq, hdot]
        ring
      rw [hterm]
      field_simp [hCpos.ne', hvnorm.ne']
    rw [henergy_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    simpa [mul_comm] using pair_weight_bound hvsum hvnorm hw hD hmin
  linarith

theorem main : OMA.R_arxiv_2610_22151_R1.H1 := by
  intro n σ τ hσ hτ hdom r hr hthin w hw
  obtain ⟨hn, hr0⟩ := hook_basic hτ hr hthin
  have hr_eq : r = idx0 hn := Fin.ext hr0
  subst hr_eq
  have hσ0 : 2 ≤ σ (idx0 hn) := by
    have hdom1 := hdom 1
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < 1) = {idx0 hn} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        idx0]
      omega
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hdom1
    omega
  let D (a b : Fin n) : ℝ :=
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j *
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (0 : ℝ)
       else if i = a ∨ i = b ∨ j = a ∨ j = b then 3 else 4)
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.1 < e.2)
  have hPne : P.Nonempty := by
    refine ⟨(idx0 hn, idxLast hn), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    show (0 : ℕ) < n - 1
    omega
  obtain ⟨⟨p, q⟩, hmem, hmin⟩ := Finset.exists_min_image P (fun e => D e.1 e.2) hPne
  have hpq : p < q := (Finset.mem_filter.mp hmem).2
  have hmin' : ∀ a b : Fin n, a < b → D p q ≤ D a b := fun a b hab =>
    hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  refine ⟨p, q, hpq, ?_, ?_⟩
  · exact upper_bound_sigma hσ hn hσ0 hw hpq
  · exact lower_bound_tau hτ hn hr hthin hw (fun _ _ => rfl) hmin'

end OMA.P_arxiv_2610_22151_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_22151_R1.H1 :=
  OMA.P_arxiv_2610_22151_R1_H1.main
