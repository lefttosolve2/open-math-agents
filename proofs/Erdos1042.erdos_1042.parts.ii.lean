import FormalConjectures.ErdosProblems.«1042»
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Complex.OpenMapping

open scoped BigOperators ENNReal Classical
open Finset Polynomial Metric

namespace E1042

theorem truncProd {ι : Type*} (J : Finset ι) {B Q : ℝ} (hB : 1 ≤ B) (hQ : 0 < Q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a : ι → ℝ, (∀ i ∈ J, 0 ≤ a i) → (∀ i ∈ J, a i ≤ B) →
      (∏ i ∈ J, a i) ≤ Q → (∏ i ∈ J, max δ (a i)) ≤ Q := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let δ := min 1 (Q / B ^ J.card)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hQ (pow_pos hBp _))
  refine ⟨δ, hδ, min_le_left _ _, fun a _ ha hp ↦ ?_⟩
  by_cases h : ∀ i ∈ J, δ ≤ a i
  · exact (prod_congr rfl fun i hi ↦ max_eq_right (h i hi)).le.trans hp
  · push Not at h
    obtain ⟨i, hi, hai⟩ := h
    have hr : (∏ j ∈ J.erase i, max δ (a j)) ≤ B ^ J.card :=
      (prod_le_prod (fun _ _ ↦ hδ.le.trans (le_max_left _ _)) fun j hj ↦
        max_le ((min_le_left _ _).trans hB) (ha j (mem_of_mem_erase hj))).trans <|
        (prod_const B).le.trans (pow_le_pow_right₀ hB (card_le_card (erase_subset _ _)))
    rw [← mul_prod_erase J (fun j ↦ max δ (a j)) hi, max_eq_left hai.le]
    exact (mul_le_mul_of_nonneg_left hr hδ.le).trans ((le_div_iff₀ (pow_pos hBp _)).1 (min_le_right _ _))

def iP (N : ℕ) : Finset (Σ _ : Fin N, Fin N) := univ.sigma fun i ↦ Ioi i

theorem capProd (F : Set ℂ) (hp : 0 < Erdos1042.transfiniteDiameter F)
    (hc : Erdos1042.transfiniteDiameter F < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ x : Fin N → ℂ, (∀ i, x i ∈ F) →
      (∏ p ∈ iP N, dist (x p.1) (x p.2)) ≤ q ^ (N.choose 2) := by
  obtain ⟨b, hb, hb1⟩ := exists_between hc
  have hbt : b ≠ ⊤ := (hb1.trans_le le_top).ne
  let q := b.toReal
  have hqp : 0 < q := ENNReal.toReal_pos (hp.trans hb).ne' hbt
  have hq1 : q < 1 := by simpa [q] using (ENNReal.toReal_lt_toReal hbt ENNReal.one_ne_top).2 hb1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_lt_of_limsup_lt hb).and (Filter.eventually_ge_atTop (2 : ℕ)))
  refine ⟨q, hqp, hq1, N, (hN N le_rfl).2, fun x hx ↦ ?_⟩
  have hmR : (N.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hN N le_rfl).2).ne'
  let P := ∏ p ∈ iP N, dist (x p.1) (x p.2)
  have hP : ENNReal.ofReal P = ∏ i : Fin N, ∏ j ∈ Ioi i, edist (x i) (x j) := by
    dsimp [P, iP]; rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ dist_nonneg, prod_sigma]; simp [edist_dist]
  have hle : ENNReal.ofReal P ^ (1 / (N.choose 2 : ℝ)) ≤ b := by
    rw [hP]
    refine le_trans ?_ (hN N le_rfl).1.le
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hw := pow_le_pow_left' hle (N.choose 2)
  rw [← ENNReal.rpow_mul_natCast, div_mul_cancel₀ _ hmR, ENNReal.rpow_one,
    show b = ENNReal.ofReal q from (ENNReal.ofReal_toReal hbt).symm, ← ENNReal.ofReal_pow hqp.le] at hw
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hqp.le _)).1 hw

theorem bddProd {F : Set ℂ} {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 0 < Q)
    (hp : ∀ x : Fin N → ℂ, (∀ i, x i ∈ F) → (∏ p ∈ iP N, dist (x p.1) (x p.2)) ≤ Q) :
    Bornology.IsBounded F := by
  by_contra hbd
  let e := Set.Infinite.natEmbedding F fun h ↦ hbd h.isCompact.isBounded
  let a (i : Fin N) : ℂ := (e i : F)
  have ha : Function.Injective a := fun i j h ↦ Fin.ext (e.injective (Subtype.ext h))
  let u : Fin N := ⟨0, by omega⟩; let v : Fin N := ⟨1, by omega⟩
  let p : Σ _ : Fin N, Fin N := ⟨u, v⟩
  have hu : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hpp : p ∈ iP N := by simp [iP, p, u, v, Fin.lt_def]
  let P := ∏ j ∈ (iP N).erase p, dist (a j.1) (a j.2)
  have hP : 0 < P := prod_pos fun j hj ↦
    dist_pos.mpr (ha.ne (show j.1 < j.2 by simpa [iP] using mem_of_mem_erase hj).ne)
  let D := ∑ i : Fin N, ‖a i‖
  have hD (i : Fin N) : ‖a i‖ ≤ D := single_le_sum (fun j _ ↦ norm_nonneg (a j)) (mem_univ i)
  have hD0 : 0 ≤ D := (norm_nonneg (a u)).trans (hD u)
  have hQp : 0 < Q / P := div_pos hQ hP
  apply hbd
  refine (isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨Q / P + 3 * D, fun z hz ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]
  by_contra! hzl
  let x (i : Fin N) : ℂ := if i = u then z else a i
  have hx (i : Fin N) : x i ∈ F := by
    by_cases hi : i = u <;> simp [x, hi]; exacts [hz, (e i).property]
  have hlg (i : Fin N) : Q / P + 2 * D < dist z (a i) := by
    have ht : ‖z‖ ≤ dist z (a i) + ‖a i‖ := by
      rw [dist_eq_norm]; simpa [sub_add_cancel] using norm_add_le (z - a i) (a i)
    linarith only [hzl, ht, hD i]
  have hsh (i j : Fin N) : dist (a i) (a j) ≤ 2 * D := by
    have ht := dist_triangle (a i) 0 (a j); rw [dist_zero_right, dist_zero_left] at ht
    linarith only [ht, hD i, hD j]
  have hrm : P ≤ ∏ j ∈ (iP N).erase p, dist (x j.1) (x j.2) := by
    refine prod_le_prod (fun _ _ ↦ dist_nonneg) fun j hj ↦ ?_
    have hne : j.1 ≠ j.2 := (show j.1 < j.2 by simpa [iP] using mem_of_mem_erase hj).ne
    by_cases hi : j.1 = u
    · have hj' : j.2 ≠ u := fun h ↦ hne (hi.trans h.symm)
      simp only [x, if_pos hi, if_neg hj']; linarith only [hsh j.1 j.2, hlg j.2, hQp]
    · by_cases hj' : j.2 = u
      · simp only [x, if_neg hi, if_pos hj']; rw [dist_comm (a j.1) z]
        linarith only [hsh j.1 j.2, hlg j.1, hQp]
      · simp [x, hi, hj']
  have hpd := hp x hx
  rw [← mul_prod_erase (iP N) (fun j ↦ dist (x j.1) (x j.2)) hpp,
    show dist (x p.1) (x p.2) = dist z (a v) by simp [p, x, hu.symm]] at hpd
  exact (not_lt_of_ge hpd) (((div_lt_iff₀ hP).1 (by linarith only [hlg v, hD0])).trans_le
    (mul_le_mul_of_nonneg_left hrm dist_nonneg))

theorem negRow {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) {δ ε t : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hs : Real.log (1 + ε / δ) + t < 0) {i : Fin n}
    (hr : (∑ j, Real.log (max δ (dist (a i) (a j)))) ≤ (n : ℝ) * t) :
    ball (a i) ε ⊆ {z | ‖∏ j, (z - a j)‖ < 1} := by
  let m (j : Fin n) := max δ (dist (a i) (a j)); let B := 1 + ε / δ
  have hB : 0 < B := by dsimp [B]; positivity
  have hm j : 0 < m j := hδ.trans_le (le_max_left _ _)
  have hpP : 0 < ∏ j, B * m j := prod_pos fun j _ ↦ mul_pos hB (hm j)
  have hpS : (∏ j, B * m j) < 1 := by
    apply (Real.log_lt_log_iff hpP zero_lt_one).1
    rw [Real.log_prod fun j _ ↦ (mul_pos hB (hm j)).ne', Real.log_one]
    simp_rw [Real.log_mul hB.ne' (hm _).ne', sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := mul_neg_of_pos_of_neg (by exact_mod_cast hn : (0 : ℝ) < n) hs
    change (n : ℝ) * Real.log B + (∑ j, Real.log (m j)) < 0
    change (n : ℝ) * (Real.log B + t) < 0 at h
    linarith only [h, hr]
  intro z hz
  change ‖∏ j, (z - a j)‖ < 1; rw [norm_prod]
  refine lt_of_le_of_lt (prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_) hpS
  have hd : ε ≤ (ε / δ) * m j := calc
    ε = (ε / δ) * δ := (div_mul_cancel₀ ε hδ.ne').symm
    _ ≤ (ε / δ) * m j := mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hε.le hδ.le)
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_le_add (mem_ball.mp hz).le (le_max_right _ _)).trans (by dsimp [B]; linarith only [hd]))

def sPair {T A : Type*} [DecidableEq T] {i j : T} (hij : i ≠ j) :
    (T → A) ≃ (A × A) × ({k : T // k ≠ i ∧ k ≠ j} → A) where
  toFun f := ((f i, f j), fun k ↦ f k)
  invFun p k := if hi : k = i then p.1.1 else if hj : k = j then p.1.2 else p.2 ⟨k, hi, hj⟩
  left_inv f := funext fun k ↦ by
    by_cases hi : k = i
    · subst k; simp
    · by_cases hj : k = j
      · subst k; simp [hij.symm]
      · simp [hi, hj]
  right_inv := by rintro ⟨⟨a, b⟩, f⟩; refine Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) (funext fun k ↦ by simp [k.2.1, k.2.2])

lemma pMarg {T A : Type*} [Fintype T] [DecidableEq T] [Fintype A] (b : A → A → ℝ)
    {i j : T} (hij : i ≠ j) :
    (Fintype.card A : ℝ) ^ 2 * (∑ s : T → A, b (s i) (s j)) =
      (Fintype.card (T → A) : ℝ) * ∑ a : A, ∑ a' : A, b a a' := by
  let W := {k : T // k ≠ i ∧ k ≠ j} → A; let e : (T → A) ≃ (A × A) × W := sPair hij
  have hc := Fintype.card_congr e; rw [Fintype.card_prod, Fintype.card_prod, ← pow_two] at hc
  have hcR : (Fintype.card (T → A) : ℝ) = (Fintype.card A : ℝ) ^ 2 * Fintype.card W := by exact_mod_cast hc
  have hs : (∑ s : T → A, b (s i) (s j)) = (Fintype.card W : ℝ) * ∑ a : A, ∑ a' : A, b a a' := by
    calc _ = ∑ p : (A × A) × W, b p.1.1 p.1.2 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = _ := by rw [Fintype.sum_prod_type]; simp [sum_const, nsmul_eq_mul, ← mul_sum, Fintype.sum_prod_type]
  rw [hs, hcR]; ring

lemma cntInc (N : ℕ) : (∑ i : Fin N, (Ioi i).card) = N.choose 2 := by
  have h (i : Fin N) : (Ioi i).card = (Fin.revPerm i).val := by rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]; omega
  simp_rw [h]
  rw [Equiv.sum_comp Fin.revPerm fun i : Fin N ↦ i.val]
  change (∑ i : Fin N, id i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  simp [sum_range_id, Nat.choose_two_right]

theorem pMean {N n : ℕ} (hN : 2 ≤ N) (b : Fin n → Fin n → ℝ) (L : ℝ)
    (h : ∀ s : Fin N → Fin n, (∑ i : Fin N, ∑ j ∈ Ioi i, b (s i) (s j)) ≤ (N.choose 2 : ℝ) * L) :
    (∑ i : Fin n, ∑ j : Fin n, b i j) ≤ (n : ℝ) ^ 2 * L := by
  by_cases hn : n = 0
  · subst n; simp
  let K : ℝ := Fintype.card (Fin N → Fin n)
  have hK : 0 < K := by
    have hne : Nonempty (Fin N → Fin n) := ⟨fun _ ↦ ⟨0, Nat.pos_of_ne_zero hn⟩⟩
    dsimp [K]; exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hC : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN
  have hs : (∑ s : Fin N → Fin n, ∑ i : Fin N, ∑ j ∈ Ioi i, b (s i) (s j)) ≤ K * ((N.choose 2 : ℝ) * L) := by
    simpa [sum_const, nsmul_eq_mul, K] using sum_le_sum (s := (univ : Finset (Fin N → Fin n))) fun s _ ↦ h s
  have hsw : (∑ s : Fin N → Fin n, ∑ i : Fin N, ∑ j ∈ Ioi i, b (s i) (s j)) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ∑ s : Fin N → Fin n, b (s i) (s j) :=
    sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
  have hct : (n : ℝ) ^ 2 * (∑ s : Fin N → Fin n, ∑ i : Fin N, ∑ j ∈ Ioi i, b (s i) (s j)) =
      (K * (N.choose 2 : ℝ)) * (∑ a : Fin n, ∑ a' : Fin n, b a a') := by
    conv_lhs => rw [hsw]; simp only [mul_sum]
    calc _ = ∑ i : Fin N, ∑ j ∈ Ioi i, K * ∑ a : Fin n, ∑ a' : Fin n, b a a' :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ by
            rw [← mul_sum]; simpa [Fintype.card_fin, K] using pMarg b (mem_Ioi.mp hj).ne
      _ = _ := by simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum, cntInc]; ring
  apply le_of_mul_le_mul_left _ (mul_pos hK hC)
  calc _ = (n : ℝ) ^ 2 * (∑ s : Fin N → Fin n, ∑ i : Fin N, ∑ j ∈ Ioi i, b (s i) (s j)) := hct.symm
    _ ≤ (n : ℝ) ^ 2 * (K * ((N.choose 2 : ℝ) * L)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem prodIdx {R M : Type*} [CommMonoid M] (s : Multiset R) (g : R → M) :
    (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]; change _ = (List.ofFn (g ∘ s.toList.get)).prod; rw [← List.map_ofFn, List.ofFn_get]; simp

theorem subCpt (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) (c : ℝ) (hc : 0 ≤ c) :
    IsCompact {z : ℂ | ‖p.eval z‖ ≤ c} := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp (p.rootSet_finite _).isBounded
  have hr (r : ℂ) (h : r ∈ p.roots) : ‖r‖ < R := by
    simpa [mem_ball, dist_zero_right] using hR (hp.mem_rootSet.mpr (by simpa using (mem_roots hp.ne_zero).1 h))
  refine isCompact_of_isClosed_isBounded (isClosed_le p.continuous.norm continuous_const)
    (isBounded_ball.subset (t := ball (0 : ℂ) (R + c + 1)) fun z hz ↦ ?_)
  rw [mem_ball, dist_zero_right]; by_contra! h
  have hb (i : Fin p.roots.toList.length) : c + 1 ≤ ‖z - p.roots.toList.get i‖ := by
    have ht := norm_add_le (z - p.roots.toList.get i) (p.roots.toList.get i); rw [sub_add_cancel] at ht
    linarith [hr _ (Multiset.mem_toList.mp (List.get_mem _ i))]
  have hL : p.roots.toList.length = p.natDegree := by simpa using (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hpr : (c + 1) ^ p.natDegree ≤ ‖p.eval z‖ := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp, prodIdx, norm_prod]
    simpa [hL] using prod_le_prod (s := univ) (fun _ _ ↦ by positivity) fun i _ ↦ hb i
  have hpw : c + 1 ≤ (c + 1) ^ p.natDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ c + 1 by linarith) (by omega : 1 ≤ p.natDegree)
  change ‖p.eval z‖ ≤ c at hz; linarith [hpw.trans hpr]

theorem compRoot (p : ℂ[X]) (hd : 0 < p.natDegree) {c : ℝ} (hc : 0 < c)
    (hbd : Bornology.IsBounded {z : ℂ | ‖p.eval z‖ < c}) {z : ℂ} (hz : ‖p.eval z‖ < c) :
    ∃ r ∈ connectedComponentIn {q : ℂ | ‖p.eval q‖ < c} z, p.eval r = 0 := by
  let S := {q : ℂ | ‖p.eval q‖ < c}; let D := ball (0 : ℂ) c; let U := connectedComponentIn S z
  have hzS : z ∈ S := hz; have hUS : U ⊆ S := connectedComponentIn_subset S z
  have hzU : z ∈ U := mem_connectedComponentIn hzS
  have hmap : IsOpenMap p.eval := by
    have han : AnalyticOnNhd ℂ p.eval Set.univ := fun v _ ↦ p.differentiable.analyticAt v
    rcases han.is_constant_or_isOpenMap with ⟨w, heq⟩ | ho
    · have : p = C w := Polynomial.funext fun x ↦ by simpa using heq x
      rw [this, natDegree_C] at hd; omega
    · exact ho
  have hpre : IsPreconnected (closure U ∩ S) :=
    (isConnected_connectedComponentIn_iff.mpr hzS).isPreconnected.subset_closure
      (fun q hq ↦ ⟨subset_closure hq, hUS hq⟩) Set.inter_subset_left
  have hpart : closure U ∩ S ⊆ U := hpre.subset_connectedComponentIn ⟨subset_closure hzU, hzS⟩ Set.inter_subset_right
  have hcl : closure (p.eval '' U) ⊆ p.eval '' closure U :=
    closure_minimal (Set.image_mono subset_closure) ((hbd.subset hUS).isCompact_closure.image p.continuous).isClosed
  have hzD : p.eval z ∈ D := by simpa [D, mem_ball, dist_zero_right] using hz
  exact ((convex_ball (0 : ℂ) c).isPreconnected.subset_of_closure_inter_subset
    (hmap _ (isOpen_lt p.continuous.norm continuous_const).connectedComponentIn)
    ⟨p.eval z, hzD, ⟨z, hzU, rfl⟩⟩ fun w hw ↦ by
      obtain ⟨q, hq, rfl⟩ := hcl hw.1
      exact ⟨q, hpart ⟨hq, by simpa [S, D, mem_ball, dist_zero_right] using hw.2⟩, rfl⟩) (mem_ball_self hc)

theorem numCompLe (f : ℂ[X]) (hf : f.Monic) {T : Set ℂ} (hTc : IsPreconnected T)
    (hTs : T ⊆ Erdos1047.strictSublevelSet f 1) {k : ℕ} (hk : 1 ≤ k)
    (hct : k ≤ (f.roots.filter (· ∈ T)).card) :
    Erdos1042.numComponents f + k ≤ f.natDegree + 1 := by
  have hdeg := f.card_roots'; have hfil := Multiset.card_le_card (Multiset.filter_le (· ∈ T) f.roots)
  have hn : 0 < f.natDegree := by omega
  let S := Erdos1047.strictSublevelSet f 1
  have hbd : Bornology.IsBounded S := (subCpt f hf hn 1 zero_le_one).isBounded.subset fun _ h ↦ (show ‖f.eval _‖ < 1 from h).le
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (f.roots.filter (· ∈ T)).card)
  let K := connectedComponentIn S t
  have hTK : T ⊆ K := hTc.subset_connectedComponentIn (Multiset.mem_filter.mp ht).2 hTs
  let W := Erdos1047.componentsIn S; let out := f.roots.filter (· ∉ T)
  let R : Set ℂ := ↑out.toFinset; let comp (r : ℂ) := connectedComponentIn S r
  have hW : W ⊆ insert K (comp '' R) := by
    rintro U ⟨z, hz, rfl⟩
    obtain ⟨r, hrU, hr0⟩ := compRoot f hn zero_lt_one hbd hz
    have hr : r ∈ f.roots := (mem_roots hf.ne_zero).2 hr0
    by_cases hrT : r ∈ T
    · exact Set.mem_insert_iff.mpr (Or.inl ((connectedComponentIn_eq hrU).trans (connectedComponentIn_eq (hTK hrT)).symm))
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨r, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hr, hrT⟩), (connectedComponentIn_eq hrU).symm⟩)
  have hRf : R.Finite := finite_toSet _
  have hbd' : W.ncard ≤ out.card + 1 :=
    (Set.ncard_le_ncard hW ((hRf.image comp).insert K)).trans <| (Set.ncard_insert_le _ _).trans <|
      Nat.add_le_add_right ((Set.ncard_image_le hRf).trans (by rw [Set.ncard_coe_finset]; exact out.toFinset_card_le)) _
  have hsm : (f.roots.filter (· ∈ T)).card + out.card = f.roots.card := by
    simpa [Multiset.card_add] using congrArg Multiset.card (Multiset.filter_add_not (· ∈ T) f.roots)
  change W.ncard + k ≤ f.natDegree + 1; omega

theorem pigeon {F : Set ℂ} (hF : IsCompact F) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {n : ℕ} (a : Fin n → ℂ), (∀ i, a i ∈ F) → ∀ G : Finset (Fin n), G.Nonempty →
      ∃ i ∈ G, G.card ≤ B * (univ.filter fun j ↦ a j ∈ ball (a i) ε).card := by
  obtain ⟨D, _, hDf, hDc⟩ := hF.finite_cover_balls (by positivity : 0 < ε / 3)
  let C := hDf.toFinset
  refine ⟨C.card + 1, by omega, fun {n} a ha G hG ↦ ?_⟩
  let rB (i : Fin n) := univ.filter fun j ↦ a j ∈ ball (a i) ε
  let nC (x : ℂ) := G.filter fun j ↦ a j ∈ ball x (ε / 3)
  obtain ⟨i, hi, hmax⟩ := exists_max_image G (fun i ↦ (rB i).card) hG
  refine ⟨i, hi, ?_⟩
  have hGs : G ⊆ C.biUnion nC := fun j hj ↦ by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hDc (ha j)); obtain ⟨hxD, hxb⟩ := Set.mem_iUnion.mp hx
    exact mem_biUnion.mpr ⟨x, hDf.mem_toFinset.mpr hxD, mem_filter.mpr ⟨hj, hxb⟩⟩
  have hloc (x : ℂ) : (nC x).card ≤ (rB i).card := by
    by_cases hx : (nC x).Nonempty
    · obtain ⟨j, hj⟩ := hx; obtain ⟨hjG, hjb⟩ := mem_filter.mp hj
      exact (card_le_card fun k hk ↦ mem_filter.mpr ⟨mem_univ _, mem_ball.mpr <| by
        have ht := dist_triangle (a k) x (a j); rw [dist_comm x (a j)] at ht
        linarith [mem_ball.mp (mem_filter.mp hk).2, mem_ball.mp hjb]⟩).trans (hmax j hjG)
    · rw [not_nonempty_iff_eq_empty.mp hx, card_empty]; exact Nat.zero_le _
  exact (card_le_card hGs).trans <| card_biUnion_le.trans <|
    (sum_le_sum fun x _ ↦ hloc x).trans <| by simp; exact Nat.mul_le_mul_right _ (by omega)

theorem goodRows (m L : ℝ) (hL : L < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 0 < n → ∀ R : Fin n → ℝ, (∀ i, m ≤ R i) → (∑ i, R i) ≤ (n : ℝ) * L →
      (n : ℝ) * c ≤ ((univ.filter fun i ↦ R i ≤ L / 2).card : ℝ) := by
  let D : ℝ := 1 + |m| + |L / 2|; let c : ℝ := (L / 2 - L) / D
  have hD : 0 < D := by dsimp [D]; linarith only [abs_nonneg m, abs_nonneg (L / 2)]
  have hcD : c * D = L / 2 - L := div_mul_cancel₀ _ hD.ne'
  have hDm : L / 2 - D ≤ m := by dsimp [D]; linarith only [le_abs_self (L / 2), neg_abs_le m]
  refine ⟨c, div_pos (by linarith only [hL]) hD, fun {n} _ R hR hm ↦ ?_⟩
  have hw : (∑ i, if R i ≤ L / 2 then D else 0) = ((univ.filter fun i ↦ R i ≤ L / 2).card : ℝ) * D := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hp (i : Fin n) : L / 2 - (if R i ≤ L / 2 then D else 0) ≤ R i := by
    split_ifs with hi
    · exact hDm.trans (hR i)
    · simpa using le_of_not_ge hi
  have hs : (n : ℝ) * (L / 2) - ((univ.filter fun i ↦ R i ≤ L / 2).card : ℝ) * D ≤ ∑ i, R i := by
    simpa [sum_sub_distrib, hw, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
      sum_le_sum (s := univ) fun i _ ↦ hp i
  apply le_of_mul_le_mul_right _ hD; rw [mul_assoc, hcD]; linarith only [hs, hm]

theorem unifAvg (F : Set ℂ) (hc : IsClosed F) (hp : 0 < Erdos1042.transfiniteDiameter F)
    (hca : Erdos1042.transfiniteDiameter F < 1) :
    IsCompact F ∧ ∃ δ L : ℝ, 0 < δ ∧ L < 0 ∧ ∀ {n : ℕ} (a : Fin n → ℂ), (∀ i, a i ∈ F) →
      (∑ i, ∑ j, Real.log (max δ (dist (a i) (a j)))) ≤ (n : ℝ) ^ 2 * L := by
  obtain ⟨q, hq, hq1, N, hN, hprod⟩ := capProd F hp hca
  have hQ := pow_pos hq (N.choose 2)
  have hbd := bddProd hN hQ hprod
  have hcpt := hbd.isCompact_closure; rw [hc.closure_eq] at hcpt
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).1 hbd
  let B : ℝ := max 1 (2 * R)
  have hdst x y (hx : x ∈ F) (hy : y ∈ F) : dist x y ≤ B := by
    have h1 := mem_closedBall.1 (hR hx); have h2 : dist 0 y ≤ R := by rw [dist_comm]; exact mem_closedBall.1 (hR hy)
    exact (dist_triangle x 0 y).trans (by linarith only [h1, h2, le_max_right (1 : ℝ) (2 * R)])
  obtain ⟨δ, hδ, _, htr⟩ := truncProd (iP N) (le_max_left _ _) hQ
  refine ⟨hcpt, δ, Real.log q, hδ, Real.log_neg hq hq1, fun a ha ↦ pMean hN _ _ fun s ↦ ?_⟩
  let w (p : Σ _ : Fin N, Fin N) := dist (a (s p.1)) (a (s p.2))
  have hW := htr w (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ hdst _ _ (ha _) (ha _)) (hprod (a ∘ s) fun i ↦ ha (s i))
  have hWp p : 0 < max δ (w p) := hδ.trans_le (le_max_left _ _)
  have hlog := Real.log_le_log (prod_pos fun p _ ↦ hWp p) hW
  rwa [Real.log_prod fun p _ ↦ (hWp p).ne', Real.log_pow, iP, sum_sigma] at hlog

theorem listFilt {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α) :
    (l.filter fun x ↦ decide (P x)).length = (univ.filter fun i : Fin l.length ↦ P (l.get i)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter]; change _ = ∑ i : Fin (l.length + 1), if P ((x :: l).get i) then 1 else 0
    rw [Fin.sum_univ_succ]; by_cases hx : P x <;> simp [hx, Nat.add_comm] <;> exact ih

end E1042

theorem OMA.solution : type_of% @Erdos1042.erdos_1042.parts.ii := by
  intro F hF hp hca; classical
  obtain ⟨hcpt, δ, L, hδ, hL, havg⟩ := E1042.unifAvg F hF hp hca
  have he : 1 < Real.exp (-(L / 2)) := by rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
  let ε := δ * (Real.exp (-(L / 2)) - 1) / 2
  have hε : 0 < ε := div_pos (mul_pos hδ (sub_pos.2 he)) (by norm_num)
  have hsmall : Real.log (1 + ε / δ) + L / 2 < 0 := by
    have hlt : 1 + ε / δ < Real.exp (-(L / 2)) := by rw [show ε / δ = (Real.exp (-(L / 2)) - 1) / 2 by dsimp [ε]; field_simp]; linarith
    have hl := Real.log_lt_log (by positivity) hlt; rw [Real.log_exp] at hl; linarith
  obtain ⟨c₀, hc₀, hgood⟩ := E1042.goodRows (Real.log δ) L hL
  obtain ⟨B, hB, hcov⟩ := E1042.pigeon hcpt hε
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  let c := c₀ / (2 * (B : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge c⁻¹
  filter_upwards [Filter.eventually_ge_atTop M] with n hnM f ⟨hm, hd, hr⟩
  have hnC : c⁻¹ ≤ (n : ℝ) := hM.trans (by exact_mod_cast hnM)
  have hcN := mul_le_mul_of_nonneg_right hnC hc.le
  rw [inv_mul_cancel₀ hc.ne'] at hcN
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    norm_num [h0] at hcN
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let W := f.roots.toList; let a : Fin W.length → ℂ := W.get
  have hln : W.length = n := by simpa [W, hd] using (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hl : 0 < W.length := hln.symm ▸ hn
  have hlR : 0 < (W.length : ℝ) := by exact_mod_cast hl
  have ha i : a i ∈ F := hr _ (Multiset.mem_toList.mp (List.get_mem W i))
  let R (i : Fin W.length) := (∑ j, Real.log (max δ (dist (a i) (a j)))) / (W.length : ℝ)
  have hRl i : Real.log δ ≤ R i := (le_div_iff₀ hlR).2 <| by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ Real.log_le_log hδ (le_max_left δ (dist (a i) (a j)))
  have hRm : (∑ i, R i) ≤ (W.length : ℝ) * L := by
    dsimp [R]; rw [← Finset.sum_div, div_le_iff₀ hlR]; nlinarith only [havg a ha]
  let G := Finset.univ.filter fun i : Fin W.length ↦ R i ≤ L / 2
  have hG : (W.length : ℝ) * c₀ ≤ (G.card : ℝ) := hgood hl R hRl hRm
  obtain ⟨i, hi, hcl⟩ := hcov a ha G (Finset.card_pos.1 (by exact_mod_cast (mul_pos hlR hc₀).trans_le hG))
  have hir : (∑ j, Real.log (max δ (dist (a i) (a j)))) ≤ (W.length : ℝ) * (L / 2) := by
    simpa [mul_comm] using (div_le_iff₀ hlR).1 (Finset.mem_filter.mp hi).2
  let T := Metric.ball (a i) ε
  have hTs : T ⊆ Erdos1047.strictSublevelSet f 1 := by
    have hbl := E1042.negRow hl a hδ hε hsmall hir
    have hfF : f = ∏ j, (Polynomial.X - Polynomial.C (a j)) :=
      ((IsAlgClosed.splits f).eq_prod_roots_of_monic hm).trans (E1042.prodIdx _ _)
    intro z hz
    change ‖f.eval z‖ < 1; rw [show f.eval z = ∏ j, (z - a j) by conv_lhs => rw [hfF]; simp [Polynomial.eval_prod]]
    exact hbl hz
  let k := (f.roots.filter (· ∈ T)).card
  have hk : (Finset.univ.filter fun j : Fin W.length ↦ a j ∈ T).card = k := by
    rw [← E1042.listFilt (· ∈ T) W, ← Multiset.coe_card, ← Multiset.filter_coe, Multiset.coe_toList]
  have hrt : (n : ℝ) * c₀ ≤ (B : ℝ) * (k : ℝ) := by
    rw [← hln]; exact hG.trans (by rw [hk] at hcl; exact_mod_cast hcl)
  have hkp : 1 ≤ k := by
    by_contra! hk0; have h0 : k = 0 := by omega
    simp [h0] at hrt; exact (not_lt_of_ge hrt) (mul_pos hnR hc₀)
  have hct := E1042.numCompLe f hm (convex_ball _ _).isPreconnected hTs hkp (le_rfl : k ≤ _)
  rw [hd] at hct
  have hctR : (Erdos1042.numComponents f : ℝ) + (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hct
  have hcF : (n : ℝ) * (2 * c) ≤ (k : ℝ) := by
    rw [show 2 * c = c₀ / (B : ℝ) by dsimp [c]; field_simp, ← mul_div_assoc, div_le_iff₀ hBR]
    simpa [mul_comm] using hrt
  nlinarith only [hctR, hcF, hcN]
