import FormalConjectures.ErdosProblems.«1013»

open Real Finset

namespace E1013

noncomputable def φ (y : ℝ) : ℝ := log y / y
noncomputable def g (y : ℝ) : ℝ := (1 - log y) / y ^ 2
noncomputable def f (d : ℝ) : ℝ := φ (d + 8) / 20
noncomputable def f' (d : ℝ) : ℝ := g (d + 8) / 20

lemma log_ge_two {y : ℝ} (hy : 8 ≤ y) : 2 ≤ log y := by
  have h8 : log 8 = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hy]

lemma g_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact le_rfl
  have hapos : 0 < a := by linarith
  set s := b / a
  have hs1 : 1 < s := (lt_div_iff₀ hapos).2 (by linarith)
  have hb : b = a * s := by dsimp [s]; field_simp
  have key : log s ≤ (s ^ 2 - 1) * (log a - 1) := by
    have := log_ge_two ha
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ log a - 1 by linarith) (show 0 ≤ s ^ 2 - 1 by nlinarith)]
  unfold g
  rw [div_le_div_iff₀ (sq_pos_of_pos hapos) (sq_pos_of_pos (by linarith)), hb, Real.log_mul hapos.ne' (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 key)]

lemma f_tangent {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) : f d + f' d * (x - d) ≤ f x := by
  have hd' : ∀ y, 8 ≤ y → HasDerivAt φ (g y) y := fun y hy => by
    refine ((hasDerivAt_log (by linarith)).div (hasDerivAt_id y) (by simp; linarith)).congr_deriv ?_
    simp only [id]; unfold g; field_simp
  have htan : ∀ {u w : ℝ}, 8 ≤ u → 8 ≤ w → φ u + g u * (w - u) ≤ φ w := fun {u w} hu hw => by
    have hcont : ∀ a b, 8 ≤ a → ContinuousOn φ (Set.Icc a b) := fun a b ha z hz => (hd' z (ha.trans hz.1)).continuousAt.continuousWithinAt
    rcases lt_trichotomy u w with h | rfl | h
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ g h (hcont u w hu) fun z hz => hd' z (by linarith [hz.1])
      have := g_mono hu hc.1.le; have : φ w - φ u = g c * (w - u) := by rw [hc', div_mul_cancel₀ _ (by linarith)]
      nlinarith
    · simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ g h (hcont w u hw) fun z hz => hd' z (by linarith [hz.1])
      have := g_mono (by linarith [hc.1]) hc.2.le; have : φ u - φ w = g c * (u - w) := by rw [hc', div_mul_cancel₀ _ (by linarith)]
      nlinarith
  have := htan (u := d + 8) (w := x + 8) (by linarith) (by linarith)
  unfold f f'; linarith

lemma f'_nonpos {d : ℝ} (hd : 0 ≤ d) : f' d ≤ 0 := by
  unfold f' g; have := log_ge_two (y := d + 8) (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by norm_num)

lemma f_ode {d : ℝ} (hd : 0 ≤ d) : 0 ≤ 1 - (d + 1) * f d + f' d * (d - d ^ 2) := by
  unfold f f' φ g
  set y := d + 8; have hypos : 0 < y := by linarith
  have hLy : log y ≤ y := (Real.log_le_sub_one_of_pos hypos).trans (by linarith)
  have e : 1 - (d + 1) * (log y / y / 20) + (1 - log y) / y ^ 2 / 20 * (d - d ^ 2) =
      (20 * y ^ 2 - (log y * (10 * d + 8) + d ^ 2 - d)) / (20 * y ^ 2) := by field_simp; dsimp [y]; ring
  rw [e]; exact div_nonneg (by nlinarith [log_ge_two (by linarith : 8 ≤ y)]) (by positivity)

section Graph
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def deg (W : Finset V) (x : V) : ℕ := #(W.filter (G.Adj x))
def e2 (W : Finset V) : ℕ := #((W ×ˢ W).filter fun p => G.Adj p.1 p.2)

lemma pairs_card (N W : Finset V) : #((N ×ˢ W).filter fun p => G.Adj p.1 p.2) = ∑ x ∈ N, deg G W x := by
  unfold deg; rw [card_filter, sum_product]; exact sum_congr rfl fun x _ => (card_filter _ _).symm

lemma e2_remove (hG : G.CliqueFree 3) (W : Finset V) (v : V) :
    e2 G (W.filter fun x => x ≠ v ∧ ¬ G.Adj v x) + 2 * ∑ w ∈ W.filter (G.Adj v), deg G W w ≤ e2 G W := by
  set W' := W.filter fun x => x ≠ v ∧ ¬ G.Adj v x; set N := W.filter (G.Adj v)
  set P1 := (N ×ˢ W).filter fun p => G.Adj p.1 p.2; set P2 := P1.image Prod.swap
  set P3 := (W' ×ˢ W').filter fun p => G.Adj p.1 p.2
  have hd12 : Disjoint P1 P2 := disjoint_left.2 fun p hp1 hp2 => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp2; simp only [P1, mem_filter, mem_product] at hp1 hq
    exact hG {v, q.1, q.2} (SimpleGraph.is3Clique_triple_iff.2 ⟨(mem_filter.1 hq.1.1).2, (mem_filter.1 hp1.1.1).2, hq.2⟩)
  have hd3 : Disjoint (P1 ∪ P2) P3 := disjoint_left.2 fun p hp hp3 => by
    simp only [P3, mem_filter, mem_product] at hp3
    rcases mem_union.1 hp with hp | hp
    · simp only [P1, mem_filter, mem_product] at hp; exact (mem_filter.1 hp3.1.1).2.2 (mem_filter.1 hp.1.1).2
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp; simp only [P1, mem_filter, mem_product] at hq; exact (mem_filter.1 hp3.1.2).2.2 (mem_filter.1 hq.1.1).2
  have hsub : P1 ∪ P2 ∪ P3 ⊆ (W ×ˢ W).filter fun p => G.Adj p.1 p.2 := fun p hp => by
    simp only [mem_filter, mem_product]
    rcases mem_union.1 hp with hp | hp
    · rcases mem_union.1 hp with hp | hp
      · simp only [P1, mem_filter, mem_product] at hp; exact ⟨⟨filter_subset _ _ hp.1.1, hp.1.2⟩, hp.2⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp; simp only [P1, mem_filter, mem_product] at hq; exact ⟨⟨hq.1.2, filter_subset _ _ hq.1.1⟩, hq.2.symm⟩
    · simp only [P3, mem_filter, mem_product] at hp; exact ⟨⟨filter_subset _ _ hp.1.1, filter_subset _ _ hp.1.2⟩, hp.2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd12, card_image_of_injective _ Prod.swap_injective, pairs_card] at this
  change #P3 + _ ≤ e2 G W; unfold e2; omega

lemma exists_good (hG : G.CliqueFree 3) (W : Finset V) (hW : W.Nonempty) :
    ∃ v ∈ W, 0 ≤ 1 - ((deg G W v : ℝ) + 1) * f ((e2 G W : ℝ) / #W) +
      f' ((e2 G W : ℝ) / #W) * (((deg G W v : ℝ) + 1) * ((e2 G W : ℝ) / #W) -
        2 * ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ)) := by
  set n : ℝ := (#W : ℝ); have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hW.card_pos
  set d : ℝ := (e2 G W : ℝ) / n; have hd0 : 0 ≤ d := by positivity
  have hsumdeg : ∑ x ∈ W, (deg G W x : ℝ) = n * d := by rw [show n * d = e2 G W by dsimp [d]; field_simp, e2, pairs_card]; push_cast; rfl
  have hS : ∑ v ∈ W, ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ) = ∑ w ∈ W, (deg G W w : ℝ) ^ 2 := by
    simp_rw [sum_filter]; rw [sum_comm]; refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, sq]; congr 1; unfold deg; congr 2; ext v; simp [G.adj_comm]
  by_contra hcon; push Not at hcon
  have hsum := sum_lt_sum_of_nonempty hW hcon; simp only [sum_const_zero] at hsum
  have hCS : (∑ x ∈ W, (deg G W x : ℝ)) ^ 2 ≤ n * ∑ x ∈ W, (deg G W x : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsumdeg] at hCS
  have hsq : n * d ^ 2 ≤ ∑ x ∈ W, (deg G W x : ℝ) ^ 2 := le_of_mul_le_mul_left (by nlinarith) hnpos
  have expand : ∑ v ∈ W, (1 - ((deg G W v : ℝ) + 1) * f d +
      f' d * (((deg G W v : ℝ) + 1) * d - 2 * ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ))) =
      n - (n * d + n) * f d + f' d * ((n * d + n) * d - 2 * ∑ x ∈ W, (deg G W x : ℝ) ^ 2) := by
    rw [← hS]; simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one, hsumdeg]; rfl
  rw [expand] at hsum
  have := mul_le_mul_of_nonpos_left (show (n * d + n) * d - 2 * ∑ x ∈ W, (deg G W x : ℝ) ^ 2 ≤ (n * d + n) * d - 2 * (n * d ^ 2) by linarith) (f'_nonpos hd0)
  have := mul_nonneg hnpos.le (f_ode hd0)
  nlinarith

lemma ind (hG : G.CliqueFree 3) : ∀ k, ∀ W : Finset V, #W = k →
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ (#W : ℝ) * f ((e2 G W : ℝ) / #W) ≤ #I := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWk
  rcases W.eq_empty_or_nonempty with rfl | hW
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨v, hvW, hgood⟩ := exists_good G hG W hW
  set W' := W.filter fun x => x ≠ v ∧ ¬ G.Adj v x; set N := W.filter (G.Adj v)
  have hcompl : W.filter (fun x => ¬ (x ≠ v ∧ ¬ G.Adj v x)) = insert v N := by
    ext x; simp only [mem_filter, mem_insert, N]
    exact ⟨fun ⟨hx, h⟩ => if hxv : x = v then Or.inl hxv else Or.inr ⟨hx, by tauto⟩,
      fun h => h.elim (fun hxv => by subst hxv; exact ⟨hvW, by simp⟩) fun ⟨hx, h⟩ => ⟨hx, fun h' => h'.2 h⟩⟩
  have hcard : #W' + (#N + 1) = #W := by rw [← card_insert_of_notMem (by simp [N] : v ∉ N), ← hcompl]; exact card_filter_add_card_filter_not _
  obtain ⟨I', hI'W', hI'ind, hI'⟩ := ih _ (by omega) W' rfl
  have hvI' : v ∉ I' := fun h => (mem_filter.1 (hI'W' h)).2.1 rfl
  refine ⟨insert v I', insert_subset hvW (hI'W'.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [coe_insert]; exact hI'ind.insert fun u hu _ => have h := (mem_filter.1 (hI'W' hu)).2.2; ⟨h, fun h' => h h'.symm⟩
  · rw [card_insert_of_notMem hvI']; push_cast
    have hremR : (e2 G W' : ℝ) + 2 * ∑ w ∈ N, (deg G W w : ℝ) ≤ e2 G W := by exact_mod_cast e2_remove G hG W v
    set n : ℝ := (#W : ℝ); set n' : ℝ := (#W' : ℝ); set D : ℝ := (#N : ℝ); set S : ℝ := ∑ w ∈ N, (deg G W w : ℝ)
    have hnn : n = n' + D + 1 := by dsimp [n, n', D]; exact_mod_cast hcard.symm.trans (by ring)
    have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hW.card_pos
    set d : ℝ := (e2 G W : ℝ) / n; set d' : ℝ := (e2 G W' : ℝ) / n'
    have he : (e2 G W : ℝ) = n * d := by dsimp [d]; field_simp
    have he' : n' * d' = (e2 G W' : ℝ) := by
      rcases eq_or_lt_of_le (Nat.zero_le #W') with h0 | h0
      · have hW'e : W' = ∅ := card_eq_zero.1 h0.symm
        have : e2 G W' = 0 := by unfold e2; rw [hW'e]; rfl
        dsimp [n']; rw [← h0, this]; simp
      · have : n' ≠ 0 := by dsimp [n']; exact_mod_cast h0.ne'
        dsimp [d']; field_simp
    have hd0 : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : n' * (f d + f' d * (d' - d)) ≤ n' * f d' := mul_le_mul_of_nonneg_left (f_tangent hd0 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have h2 : f' d * (n' * d') ≥ f' d * ((D + 1) * d - 2 * S) + f' d * (n' * d) := by
      rw [← mul_add]; exact mul_le_mul_of_nonpos_left (by rw [he']; nlinarith) (f'_nonpos hd0)
    change 0 ≤ 1 - (D + 1) * f d + f' d * ((D + 1) * d - 2 * S) at hgood
    show n * f d ≤ (#I' : ℝ) + 1; nlinarith

lemma alpha_big (hG : G.CliqueFree 3) (W : Finset V) (hW : 64 ≤ #W) :
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ Real.sqrt (#W * log #W) / 80 ≤ #I := by
  set m : ℝ := (#W : ℝ); have hm64 : (64 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hW
  have hlogm : 1 ≤ log m := by linarith [log_ge_two (y := m) (by linarith)]
  set T := Real.sqrt (m * log m)
  have hT2 : T ^ 2 = m * log m := Real.sq_sqrt (by positivity)
  have hTm : Real.sqrt m ≤ T := Real.sqrt_le_sqrt (by nlinarith)
  have hsm : 8 ≤ Real.sqrt m := by rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by linarith)
  have hWne : W.Nonempty := card_pos.1 (by omega)
  set t := (e2 G W : ℝ) / #W
  rcases le_or_gt T t with h | h
  · have ⟨v, _, hvdeg⟩ : ∃ v ∈ W, t ≤ deg G W v := by
      by_contra h'; push Not at h'; have hs := sum_lt_sum_of_nonempty hWne h'
      rw [sum_const, nsmul_eq_mul, show (#W : ℝ) * t = e2 G W by dsimp [t]; field_simp [show (#W : ℝ) ≠ 0 by positivity]] at hs
      have : (e2 G W : ℝ) = ∑ x ∈ W, (deg G W x : ℝ) := by exact_mod_cast pairs_card G W W
      linarith
    refine ⟨W.filter (G.Adj v), filter_subset _ _, fun a ha b hb _ hadj => ?_, by change _ ≤ (deg G W v : ℝ); linarith⟩
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    exact hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨ha.2, hb.2, hadj⟩)
  · obtain ⟨I, hIW, hI, hIc⟩ := ind G hG _ W rfl
    refine ⟨I, hIW, hI, ?_⟩
    have hfa : f T ≤ f t := by nlinarith [f_tangent (d := T) (x := t) (by linarith) (by positivity), f'_nonpos (d := T) (by linarith)]
    have hmf : m * f T ≤ #I := (mul_le_mul_of_nonneg_left hfa (by positivity)).trans hIc
    unfold f φ at hmf
    have hlogT : log m / 2 ≤ log (T + 8) := by
      rw [← Real.log_sqrt (by positivity)]; exact Real.log_le_log (by positivity) (by linarith)
    have key : T / 80 ≤ m * (log (T + 8) / (T + 8) / 20) := by
      rw [div_le_iff₀ (by norm_num), show m * (log (T + 8) / (T + 8) / 20) * 80 = 4 * m * log (T + 8) / (T + 8) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith

lemma alpha_all (hG : G.CliqueFree 3) (W : Finset V) (hW : 1 ≤ #W) :
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ Real.sqrt #W / 80 ≤ #I := by
  rcases le_or_gt 64 #W with h | h
  · obtain ⟨I, hIW, hI, hc⟩ := alpha_big G hG W h
    have := log_ge_two (y := (#W : ℝ)) (by exact_mod_cast (by omega : 8 ≤ #W))
    exact ⟨I, hIW, hI, le_trans (by gcongr; nlinarith) hc⟩
  · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #W)
    have : Real.sqrt #W ≤ 8 := by rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : #W ≤ 64))
    exact ⟨{v}, by simpa using hv, by simp, by simp; linarith⟩

def Cov (W : Finset V) (r : ℕ) : Prop :=
  ∃ col : V → ℕ, (∀ v ∈ W, col v < r) ∧ ∀ v ∈ W, ∀ w ∈ W, G.Adj v w → col v ≠ col w

lemma Cov.mono {W : Finset V} {r r' : ℕ} (h : Cov G W r) (hr : r ≤ r') : Cov G W r' :=
  let ⟨col, h1, h2⟩ := h; ⟨col, fun v hv => lt_of_lt_of_le (h1 v hv) hr, h2⟩

lemma phase (T : ℕ) (hT : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) (R : ℕ)
    (hsmall : ∀ W : Finset V, #W < T → Cov G W R)
    (hbig : ∀ W : Finset V, T ≤ #W → ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ 2 * δ * Real.sqrt #W ≤ #I) :
    ∀ k, ∀ W : Finset V, #W = k → Cov G W (⌊Real.sqrt #W / δ⌋₊ + 1 + R) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWk
  rcases lt_or_ge #W T with h | h
  · exact (hsmall W h).mono G (by omega)
  obtain ⟨I, hIW, hI, hIc⟩ := hbig W h
  have hcard : #(W \ I) = #W - #I := card_sdiff_of_subset hIW
  have hIle : #I ≤ #W := card_le_card hIW
  have hsm : 0 < Real.sqrt #W := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < #W by omega))
  have hIpos : 0 < #I := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * δ * Real.sqrt #W) hIc
  obtain ⟨col, h1, h2⟩ := ih _ (by omega) (W \ I) rfl
  have hdec : Real.sqrt #(W \ I) ≤ Real.sqrt #W - δ := by
    have ha2 : Real.sqrt #W ^ 2 = #W := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt #(W \ I) ^ 2 = #(W \ I) := Real.sq_sqrt (by positivity)
    have hba : Real.sqrt #(W \ I) ≤ Real.sqrt #W := Real.sqrt_le_sqrt (by exact_mod_cast card_le_card sdiff_subset)
    have hcR : ((#(W \ I) : ℕ) : ℝ) = #W - #I := by rw [hcard, Nat.cast_sub hIle]
    have : 2 * Real.sqrt #W * δ ≤ 2 * Real.sqrt #W * (Real.sqrt #W - Real.sqrt #(W \ I)) := by nlinarith
    linarith [le_of_mul_le_mul_left this (by linarith)]
  have hfl : ⌊Real.sqrt #(W \ I) / δ⌋₊ + 1 ≤ ⌊Real.sqrt #W / δ⌋₊ := by
    have hge : 1 ≤ Real.sqrt #W / δ := (le_div_iff₀ hδ).2 (by linarith [Real.sqrt_nonneg (#(W \ I) : ℝ)])
    have h4 := Nat.floor_le_floor ((div_sub_one hδ.ne').symm ▸ div_le_div_of_nonneg_right hdec hδ.le)
    rw [Nat.floor_sub_one] at h4
    have : 1 ≤ ⌊Real.sqrt #W / δ⌋₊ := Nat.le_floor (by simpa using hge)
    omega
  let r := ⌊Real.sqrt #(W \ I) / δ⌋₊ + 1 + R
  refine Cov.mono G (show Cov G W (r + 1) from ⟨fun v => if v ∈ I then r else col v, fun v hv => ?_, fun v hv w hw hvw => ?_⟩) (by omega)
  · by_cases hvI : v ∈ I
    · simp [hvI]
    · simp only [hvI, if_false]; exact Nat.lt_succ_of_lt (h1 v (mem_sdiff.2 ⟨hv, hvI⟩))
  · by_cases hvI : v ∈ I <;> by_cases hwI : w ∈ I
    · exact absurd hvw (hI hvI hwI (G.ne_of_adj hvw))
    · simp only [hvI, hwI, if_true, if_false]; exact (h1 w (mem_sdiff.2 ⟨hw, hwI⟩)).ne'
    · simp only [hvI, hwI, if_true, if_false]; exact (h1 v (mem_sdiff.2 ⟨hv, hvI⟩)).ne
    · simp only [hvI, hwI, if_false]; exact h2 v (mem_sdiff.2 ⟨hv, hvI⟩) w (mem_sdiff.2 ⟨hw, hwI⟩) hvw

end Graph

lemma chi_bounds {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hk : G.chromaticNumber = k) :
    (k : ℝ) ≤ 160 * Real.sqrt n + 1 ∧ (4096 ≤ n → (k : ℝ) ≤ 600 * (Real.sqrt n / Real.sqrt (log n))) := by
  have hkle : ∀ r, Cov G (univ : Finset (Fin n)) r → k ≤ r := fun r ⟨col, h1, h2⟩ => by
    have := SimpleGraph.chromaticNumber_le_iff_colorable.2 ⟨SimpleGraph.Coloring.mk (fun v => ⟨col v, h1 v (mem_univ v)⟩)
      fun {v w} hvw heq => h2 v (mem_univ v) w (mem_univ w) hvw (by simpa using heq)⟩
    rw [hk] at this; exact_mod_cast this
  have hP1 : ∀ W : Finset (Fin n), Cov G W (⌊160 * Real.sqrt #W⌋₊ + 1) := fun W => by
    have := phase G 1 le_rfl (1 / 160) (by norm_num) 0
      (fun W hW => ⟨fun _ => 0, fun v hv => by simp [card_eq_zero.1 (by omega : #W = 0)] at hv, fun v hv => by simp [card_eq_zero.1 (by omega : #W = 0)] at hv⟩)
      (fun W hW => let ⟨I, hIW, hI, hc⟩ := alpha_all G hG W hW; ⟨I, hIW, hI, by linarith⟩) _ W rfl
    simpa [div_eq_mul_inv, mul_comm] using this
  refine ⟨?_, fun hn => ?_⟩
  · have h1 := hkle _ (hP1 univ); simp only [card_univ, Fintype.card_fin] at h1
    have h2 : (k : ℝ) ≤ (⌊160 * Real.sqrt n⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    linarith [Nat.floor_le (show 0 ≤ 160 * Real.sqrt n by positivity)]
  set T2 := Nat.sqrt n; set a := Real.sqrt n; have ha2 : a ^ 2 = n := Real.sq_sqrt (by positivity)
  have ha64 : 64 ≤ a := by rw [show (64 : ℝ) = Real.sqrt (64 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hT2a : (T2 : ℝ) ≤ a := Real.nat_sqrt_le_real_sqrt
  have haT2 : a ≤ T2 + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hT2_64 : 64 ≤ T2 := by
    by_contra hc; push Not at hc
    have := Nat.lt_succ_sqrt n; have : T2 * T2 ≤ 63 * 63 := Nat.mul_le_mul (by omega) (by omega); nlinarith
  have hT2R : (64 : ℝ) ≤ T2 := by exact_mod_cast hT2_64
  have hlogT2 : log n ≤ 4 * log T2 := by
    have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ (T2 : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ T2) 4
      have : (a / 2) ^ 4 = (a ^ 2) ^ 2 / 16 := by ring
      nlinarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogT2pos : 0 < log (T2 : ℝ) := Real.log_pos (by linarith)
  set δ2 := Real.sqrt (log T2) / 160
  have hδ2pos : 0 < δ2 := div_pos (Real.sqrt_pos.2 hlogT2pos) (by norm_num)
  have P2 := phase G T2 (by omega) δ2 hδ2pos (⌊160 * Real.sqrt T2⌋₊ + 1)
    (fun W hW => (hP1 W).mono G (by have := Nat.floor_le_floor (show 160 * Real.sqrt #W ≤ 160 * Real.sqrt T2 by linarith [Real.sqrt_le_sqrt (show (#W : ℝ) ≤ T2 by exact_mod_cast hW.le)]); omega))
    (fun W hW => by
      obtain ⟨I, hIW, hI, hc⟩ := alpha_big G hG W (le_trans hT2_64 hW)
      refine ⟨I, hIW, hI, le_trans ?_ hc⟩
      rw [Real.sqrt_mul (by positivity)]
      have := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (show (T2 : ℝ) ≤ #W by exact_mod_cast hW))
      dsimp [δ2]; nlinarith [Real.sqrt_nonneg (#W : ℝ)])
  have hK := hkle _ (P2 _ univ rfl); simp only [card_univ, Fintype.card_fin] at hK
  have hKR : (k : ℝ) ≤ ⌊a / δ2⌋₊ + 1 + (⌊160 * Real.sqrt T2⌋₊ + 1) := by exact_mod_cast hK
  have f1 : (⌊a / δ2⌋₊ : ℝ) ≤ a / δ2 := Nat.floor_le (by positivity)
  have f2 : (⌊160 * Real.sqrt T2⌋₊ : ℝ) ≤ 160 * Real.sqrt T2 := Nat.floor_le (by positivity)
  set ℓ := Real.sqrt (log n); have hlogn : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hℓpos : 0 < ℓ := Real.sqrt_pos.2 hlogn; have hℓ2 : ℓ ^ 2 = log n := Real.sq_sqrt hlogn.le
  have hlogle : log (n : ℝ) ≤ 2 * a := by
    have : log (n : ℝ) = 2 * log a := by rw [← ha2, Real.log_pow]; push_cast; ring
    linarith [Real.log_le_sub_one_of_pos (show 0 < a by linarith)]
  have t1 : a / δ2 ≤ 320 * (a / ℓ) := by
    have hs : ℓ / 2 ≤ Real.sqrt (log T2) := by
      rw [show ℓ / 2 = Real.sqrt (log n / 4) by rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    dsimp [δ2]; rw [div_div_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hlogT2pos)]
    have : 320 * (a / ℓ) * (ℓ / 2) = a * 160 := by field_simp; ring
    nlinarith [show 0 ≤ 320 * (a / ℓ) by positivity]
  have t2 : 160 * Real.sqrt T2 ≤ 240 * (a / ℓ) := by
    have hs1 : Real.sqrt T2 ≤ Real.sqrt a := Real.sqrt_le_sqrt hT2a
    have hX : Real.sqrt a * ℓ ≤ 3 / 2 * a := (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : 2 ≠ 0)).1
      (by rw [mul_pow, Real.sq_sqrt (by linarith), hℓ2]; nlinarith)
    rw [mul_div_assoc', le_div_iff₀ hℓpos]; nlinarith
  have t3 : 2 ≤ 2 * (a / ℓ) := by
    rw [le_mul_iff_one_le_right (by norm_num), le_div_iff₀ hℓpos]; nlinarith
  have : 0 ≤ a / ℓ := by positivity
  linarith

open Filter in
theorem main : ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    c * (Real.log k / Real.log (Real.log k)) * k ^ 2 ≤ (Erdos1013.h3 k : ℝ) := by
  refine ⟨1 / 360000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 51201] with k hk
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}.Nonempty := by
    obtain ⟨n, G, hω, hχ⟩ := SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq k (by omega)
    exact ⟨n, G, fun s hs => by have := hs.isClique.card_le_cliqueNum; rw [hs.card_eq, hω] at this; omega, hχ⟩
  obtain ⟨G, hG, hχ⟩ := Nat.sInf_mem hne; classical
  obtain ⟨b1, b2⟩ := chi_bounds G hG hχ
  set n := sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}
  change _ ≤ (n : ℝ)
  have hkR : (51201 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (102400 : ℝ) ≤ n := by rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]; nlinarith
  have b2' := b2 (by exact_mod_cast (show (4096 : ℝ) ≤ n by linarith))
  have hlogn : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have hk2 : (k : ℝ) ^ 2 * log n ≤ 360000 * n := by
    rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hlogn)] at b2'
    have h2 := mul_self_le_mul_self (by positivity) b2'
    rw [show (k : ℝ) * Real.sqrt (log n) * ((k : ℝ) * Real.sqrt (log n)) = (k : ℝ) ^ 2 * (Real.sqrt (log n) * Real.sqrt (log n)) by ring,
      show 600 * Real.sqrt n * (600 * Real.sqrt n) = 360000 * (Real.sqrt n * Real.sqrt n) by ring,
      Real.mul_self_sqrt hlogn.le, Real.mul_self_sqrt (by positivity)] at h2
    exact h2
  have hlogk : log (k : ℝ) ≤ log n := Real.log_le_log (by linarith) (by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)])
  have hlk : 2.75 ≤ log (k : ℝ) := by
    have : log (16 : ℝ) = 4 * log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 16) (by linarith : (16 : ℝ) ≤ k)]
  have hllk : 1 ≤ log (log (k : ℝ)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have : log (k : ℝ) / log (log k) ≤ log n := (div_le_self (by linarith) hllk).trans hlogk
  nlinarith [sq_nonneg (k : ℝ)]

end E1013

theorem OMA.solution : type_of% @Erdos1013.erdos_1013.variants.graver_yackel := E1013.main
