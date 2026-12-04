import OMAStatements.S_mo_372427
open OMA.S_mo_372427
open scoped BigOperators Topology
open Filter
namespace OMA.Mo372427

private def base (i : Fin 5) : ℂ := if i.val < 3 then 1 else -2

private def lin (s : Finset (Fin 5)) (t : ℂ) : ℂ :=
  ∑ i ∈ s, (base i + t)

private lemma lin_eq (s : Finset (Fin 5)) (t : ℂ) :
    lin s t = (∑ i ∈ s, base i) + (s.card : ℂ) * t := by
  simp [lin, Finset.sum_add_distrib, nsmul_eq_mul]

private lemma lin_cont (s : Finset (Fin 5)) : ContinuousAt (lin s) 0 := by
  simp only [show lin s = (fun t => (∑ i ∈ s, base i) + (s.card : ℂ) * t) from
    funext (lin_eq s)]
  fun_prop

private noncomputable def punctured : Filter ℂ := 𝓝[≠] 0

private lemma punctured_ne : ∀ᶠ t in punctured, t ≠ 0 :=
  eventually_nhdsWithin_of_forall (fun _ ht => ht)

private lemma lin_eventually (s : Finset (Fin 5)) (hs : s.Nonempty) :
    ∀ᶠ t in punctured, lin s t ≠ 0 := by
  by_cases hz : lin s 0 = 0
  · have hs' : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    have hz' : (∑ i ∈ s, base i) = 0 := by simpa [lin] using hz
    filter_upwards [punctured_ne] with t ht
    simpa [lin_eq, hz'] using mul_ne_zero hs' ht
  · exact mem_nhdsWithin_of_mem_nhds ((lin_cont s).eventually_ne hz)

private lemma all_lin_eventually :
    ∀ᶠ t in punctured, ∀ s : Finset (Fin 5), s.Nonempty → lin s t ≠ 0 := by
  apply eventually_all.mpr
  intro s
  by_cases hs : s.Nonempty
  · exact (lin_eventually s hs).mono fun _ ht _ => ht
  · exact Eventually.of_forall fun _ h => (hs h).elim

private noncomputable def curveVal (t : ℂ) : Fin 5 → ℂ := by
  classical
  exact if ∀ s : Finset (Fin 5), s.Nonempty → lin s t ≠ 0 then
    (fun i => base i + t) else (fun _ => 1)

private lemma curveVal_good (t : ℂ)
    (h : ∀ s : Finset (Fin 5), s.Nonempty → lin s t ≠ 0) :
    curveVal t = (fun i => base i + t) := by
  unfold curveVal
  exact if_pos h

private noncomputable def curve (t : ℂ) : Complement 5 := by
  classical
  refine ⟨curveVal t, ?_⟩
  intro s hs
  by_cases h : ∀ s : Finset (Fin 5), s.Nonempty → lin s t ≠ 0
  · rw [curveVal_good t h]
    exact h s hs
  · have he : curveVal t = (fun _ => 1) := by
      unfold curveVal
      exact if_neg h
    rw [he]
    have hc : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    simpa using hc

private lemma curve_good (t : ℂ)
    (h : ∀ s : Finset (Fin 5), s.Nonempty → lin s t ≠ 0) :
    (curve t).val = (fun i => base i + t) :=
  curveVal_good t h

private def incidence (s : Fin 5 → Finset (Fin 5)) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if j ∈ s i then 1 else 0

private lemma wedge_eq (s : Fin 5 → Finset (Fin 5)) (x : Complement 5) :
    wedgeCoefficient s x =
      (∏ i, (∑ j ∈ s i, x.val j)⁻¹) * (incidence s).det := by
  classical
  let d : Fin 5 → ℂ := fun i => (∑ j ∈ s i, x.val j)⁻¹
  have he : (Matrix.of fun i j : Fin 5 => if j ∈ s i then d i else 0) =
      Matrix.diagonal d * incidence s := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hj : j ∈ s i <;> simp [incidence, hj]
  change (Matrix.of fun i j : Fin 5 => if j ∈ s i then d i else 0).det = _
  rw [he, Matrix.det_mul, Matrix.det_diagonal]

private noncomputable def factors (s : Finset (Fin 5)) (t : ℂ) : ℂ :=
  if lin s 0 = 0 then (s.card : ℂ)⁻¹ else (lin s t)⁻¹

private lemma factors_cont (s : Finset (Fin 5)) :
    ContinuousAt (factors s) 0 := by
  by_cases h : lin s 0 = 0
  · rw [show factors s = (fun _ => (s.card : ℂ)⁻¹) from
      funext (fun t => if_pos h)]
    exact continuousAt_const
  · rw [show factors s = (fun t => (lin s t)⁻¹) from
      funext (fun t => if_neg h)]
    exact (lin_cont s).inv₀ h

private noncomputable def vanish (s : Fin 5 → Finset (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter fun i => lin (s i) 0 = 0

private lemma mem_vanish (s : Fin 5 → Finset (Fin 5)) (i : Fin 5) :
    i ∈ vanish s ↔ lin (s i) 0 = 0 := by
  classical
  simp [vanish]

private lemma factors_eq (s : Fin 5 → Finset (Fin 5)) (i : Fin 5) (t : ℂ)
    (ht : t ≠ 0) :
    factors (s i) t = (if i ∈ vanish s then t else 1) * (lin (s i) t)⁻¹ := by
  by_cases h : lin (s i) 0 = 0
  · have h' : (∑ j ∈ s i, base j) = 0 := by simpa [lin] using h
    simp [factors, mem_vanish, h, lin_eq, h', mul_inv_rev, ht]
  · simp [factors, mem_vanish, h]

private noncomputable def scaled (f : Complement 5 → ℂ) (t : ℂ) : ℂ :=
  t ^ 4 * f (curve t)

private lemma scaled_eq (s : Fin 5 → Finset (Fin 5)) (hc : (vanish s).card ≤ 4) :
    scaled (wedgeCoefficient s) =ᶠ[punctured]
      fun t => t ^ (4 - (vanish s).card) * (∏ i, factors (s i) t) * (incidence s).det := by
  classical
  filter_upwards [all_lin_eventually, punctured_ne] with t ht hn
  have hp : (∏ i : Fin 5, (if i ∈ vanish s then t else 1)) = t ^ (vanish s).card := by
    rw [← Finset.prod_filter]
    simp
  simp_rw [factors_eq s _ t hn]
  rw [Finset.prod_mul_distrib, hp]
  rw [scaled, wedge_eq, curve_good t ht]
  change t ^ 4 * ((∏ i, (lin (s i) t)⁻¹) * (incidence s).det) = _
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hc]

private lemma scaled_limit (s : Fin 5 → Finset (Fin 5)) (hc : (vanish s).card ≤ 4) :
    Tendsto (scaled (wedgeCoefficient s)) punctured
      (𝓝 ((0 : ℂ) ^ (4 - (vanish s).card) * (∏ i, factors (s i) 0) * (incidence s).det)) := by
  refine Tendsto.congr' (scaled_eq s hc).symm ?_
  have hp : Tendsto (fun t : ℂ => ∏ i : Fin 5, factors (s i) t) punctured
      (𝓝 (∏ i : Fin 5, factors (s i) 0)) :=
    tendsto_finsetProd _ fun i _ => (factors_cont (s i)).continuousWithinAt
  have ha : Tendsto (fun t : ℂ => t) punctured (𝓝 0) := nhdsWithin_le_nhds
  exact ((ha.pow _).mul hp).mul tendsto_const_nhds

end OMA.Mo372427

namespace OMA.Mo372427

private lemma mem_path (p : Fin 5 → Option (Fin 5)) (i j : Fin 5) :
    j ∈ pathLabels p i ↔ ∃ k < 5, (parentStep p)^[k] (some i) = some j := by
  simp [pathLabels, Finset.mem_filterMap, Finset.mem_image]

private lemma path_self (p : Fin 5 → Option (Fin 5)) (i : Fin 5) :
    i ∈ pathLabels p i := by
  exact (mem_path p i i).2 ⟨0, by decide, rfl⟩

private lemma root_child (p : Fin 5 → Option (Fin 5)) (k : ℕ) (i : Fin 5)
    (h : (parentStep p)^[k] (some i) = none) : ∃ r, p r = none := by
  induction k generalizing i with
  | zero => simp at h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    cases hp : p i with
    | none => exact ⟨i, hp⟩
    | some j =>
      apply ih j
      simpa only [parentStep, hp] using h

private lemma second_child (p : Fin 5 → Option (Fin 5)) (r : Fin 5) (k : ℕ) (i : Fin 5)
    (hi : i ≠ r) (h : (parentStep p)^[k] (some i) = none) :
    ∃ j, j ≠ r ∧ (p j = none ∨ p j = some r) := by
  induction k generalizing i with
  | zero => simp at h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    cases hp : p i with
    | none => exact ⟨i, hi, Or.inl hp⟩
    | some j =>
      by_cases hj : j = r
      · exact ⟨i, hi, Or.inr (hj ▸ hp)⟩
      · apply ih j hj
        simpa only [parentStep, hp] using h

private lemma path_single (p : Fin 5 → Option (Fin 5)) (i : Fin 5) (h : p i = none) :
    pathLabels p i = {i} := by
  ext j
  rw [mem_path, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, he⟩
    interval_cases k <;> simp_all [Function.iterate_succ_apply, parentStep]
  · rintro rfl
    exact ⟨0, by decide, rfl⟩

private lemma path_pair (p : Fin 5 → Option (Fin 5)) (i r : Fin 5)
    (hi : p i = some r) (hr : p r = none) : pathLabels p i = {i, r} := by
  ext j
  rw [mem_path, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, he⟩
    interval_cases k <;> simp_all [Function.iterate_succ_apply, parentStep]
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by simpa [parentStep] using hi⟩

private lemma lin_single (i : Fin 5) : lin {i} 0 ≠ 0 := by
  fin_cases i <;> norm_num [lin, base]

private lemma lin_pair (i j : Fin 5) (h : i ≠ j) : lin {i, j} 0 ≠ 0 := by
  rw [lin, Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;> norm_num [base] at *

private lemma tree_card (p : Fin 5 → Option (Fin 5)) (hp : RootedTree p) :
    (vanish (pathLabels p)).card ≤ 3 := by
  classical
  obtain ⟨r, hr⟩ := root_child p 5 0 (hp 0)
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, i ≠ r := exists_ne r
  obtain ⟨j, hj, hjp⟩ := second_child p r 5 i hi (hp i)
  have hnr : r ∉ vanish (pathLabels p) := by
    rw [mem_vanish, path_single p r hr]
    exact lin_single r
  have hnj : j ∉ vanish (pathLabels p) := by
    rw [mem_vanish]
    rcases hjp with h | h
    · rw [path_single p j h]
      exact lin_single j
    · rw [path_pair p j r h hr]
      exact lin_pair j r hj
  have hsub : vanish (pathLabels p) ⊆ Finset.univ \ {j, r} := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨fun h => hnj (h ▸ hx), fun h => hnr (h ▸ hx)⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simpa using hj), Finset.card_singleton] at hc

private def special (i : Fin 5) : Finset (Fin 5) :=
  if i = 0 then {0, 1, 3}
  else if i = 1 then {0, 2, 3}
  else if i = 2 then {1, 2, 3}
  else if i = 3 then {0, 1, 4}
  else {0}

private lemma special_nonempty (i : Fin 5) : (special i).Nonempty := by
  fin_cases i <;> decide

private lemma lin_triple (a b c : Fin 5) (ha : a ∉ ({b, c} : Finset (Fin 5))) (hb : b ≠ c) :
    lin {a, b, c} 0 = base a + (base b + base c) := by
  simp [lin, Finset.sum_insert ha, Finset.sum_insert (show b ∉ {c} by simpa using hb)]

private lemma special_card : (vanish special).card = 4 := by
  have he : vanish special = {0, 1, 2, 3} := by
    ext i
    rw [mem_vanish]
    fin_cases i
    · change lin (special 0) 0 = 0 ↔ (0 : Fin 5) ∈ _
      rw [show special 0 = _ from (by decide : special 0 = {0, 1, 3}),
        lin_triple 0 1 3 (by decide) (by decide)]
      norm_num [base, Fin.ext_iff]
    · change lin (special 1) 0 = 0 ↔ (1 : Fin 5) ∈ _
      rw [show special 1 = _ from (by decide : special 1 = {0, 2, 3}),
        lin_triple 0 2 3 (by decide) (by decide)]
      norm_num [base, Fin.ext_iff]
    · change lin (special 2) 0 = 0 ↔ (2 : Fin 5) ∈ _
      rw [show special 2 = _ from (by decide : special 2 = {1, 2, 3}),
        lin_triple 1 2 3 (by decide) (by decide)]
      norm_num [base, Fin.ext_iff]
    · change lin (special 3) 0 = 0 ↔ (3 : Fin 5) ∈ _
      rw [show special 3 = _ from (by decide : special 3 = {0, 1, 4}),
        lin_triple 0 1 4 (by decide) (by decide)]
      norm_num [base, Fin.ext_iff]
    · change lin (special 4) 0 = 0 ↔ (4 : Fin 5) ∈ _
      rw [show special 4 = _ from (by decide : special 4 = {0})]
      simpa [Fin.ext_iff] using lin_single 0
  rw [he]
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private lemma special_det : (incidence special).det = -1 := by
  let A : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of fun i j => if j ∈ special i then 1 else 0
  have hA : A.det = -1 := by decide +kernel
  have he : A.map (Int.castRingHom ℂ) = incidence special := by
    ext i j
    by_cases h : j ∈ special i <;> simp [A, incidence, h]
  rw [← he]
  change ((Int.castRingHom ℂ).mapMatrix A).det = -1
  rw [← RingHom.map_det, hA]
  norm_num

end OMA.Mo372427

namespace OMA.Mo372427

private noncomputable def lower : Submodule ℂ (Complement 5 → ℂ) where
  carrier := {f | Tendsto (scaled f) punctured (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun t : ℂ => t ^ 4 * (0 : ℂ)) punctured (𝓝 0)
    simpa only [mul_zero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℂ => (0 : ℂ)) punctured (𝓝 0))
  add_mem' := by
    intro f g hf hg
    change Tendsto (scaled f) punctured (𝓝 0) at hf
    change Tendsto (scaled g) punctured (𝓝 0) at hg
    change Tendsto (fun t : ℂ => t ^ 4 * (f (curve t) + g (curve t))) punctured (𝓝 0)
    simp_rw [mul_add]
    simpa only [scaled, add_zero] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto (scaled f) punctured (𝓝 0) at hf
    change Tendsto (fun t : ℂ => t ^ 4 * (c * f (curve t))) punctured (𝓝 0)
    have hc : Tendsto (fun _ : ℂ => c) punctured (𝓝 c) := tendsto_const_nhds
    simp_rw [mul_left_comm (_ ^ 4) c]
    simpa only [scaled, mul_zero] using hc.mul hf

private lemma tree_lower (p : Fin 5 → Option (Fin 5)) (hp : RootedTree p) :
    wedgeCoefficient (pathLabels p) ∈ lower := by
  have h := tree_card p hp
  have h4 : (vanish (pathLabels p)).card ≤ 4 := by omega
  have hn : 4 - (vanish (pathLabels p)).card ≠ 0 := by omega
  change Tendsto (scaled (wedgeCoefficient (pathLabels p))) punctured (𝓝 0)
  simpa [zero_pow hn] using scaled_limit (pathLabels p) h4

private lemma special_not_lower : wedgeCoefficient special ∉ lower := by
  intro h
  change Tendsto (scaled (wedgeCoefficient special)) punctured (𝓝 0) at h
  have h4 : (vanish special).card ≤ 4 := by rw [special_card]
  have hl := scaled_limit special h4
  rw [special_card] at hl
  simp only [Nat.sub_self, pow_zero, one_mul] at hl
  have hp : (∏ i : Fin 5, factors (special i) 0) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hc : ((special i).card : ℂ) ≠ 0 := by
      exact_mod_cast (special_nonempty i).card_ne_zero
    by_cases hz : lin (special i) 0 = 0 <;> simp [factors, hz, hc]
  have hd : (incidence special).det ≠ 0 := by rw [special_det]; norm_num
  have : punctured.NeBot := by unfold punctured; infer_instance
  exact mul_ne_zero hp hd (tendsto_nhds_unique hl h)

end OMA.Mo372427

open OMA.Mo372427 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372427.main) := by
  intro h
  have hm : wedgeCoefficient special ∈ Submodule.span ℂ
      {f : Complement 5 → ℂ | ∃ supports : Fin 5 → Finset (Fin 5),
        (∀ i, (supports i).Nonempty) ∧ f = wedgeCoefficient supports} :=
    Submodule.subset_span ⟨special, special_nonempty, rfl⟩
  rw [h 5] at hm
  apply special_not_lower
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨p, hp, rfl⟩
  exact tree_lower p hp
