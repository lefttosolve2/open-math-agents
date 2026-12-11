import OMAStatements.S_mo_398178

namespace OMA.P398178

open OMA.S_mo_398178 Real Finset intervalIntegral
open scoped Pointwise RealInnerProductSpace Real

noncomputable abbrev U := unitVec

lemma inner_u (x : Plane) (θ : ℝ) : ⟪x, U θ⟫ = x 0 * cos θ + x 1 * sin θ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, U, unitVec]; ring

lemma norm_u (θ : ℝ) : ‖U θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, U, unitVec, cos_sq_add_sin_sq]

lemma inner_u_le (x : Plane) (θ : ℝ) : ⟪x, U θ⟫ ≤ ‖x‖ :=
  (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <| by rw [norm_u, mul_one]

lemma u_2pi (θ : ℝ) : U (θ + 2 * π) = U θ := by
  ext i; fin_cases i <;> simp [U, unitVec, cos_add_two_pi, sin_add_two_pi]

lemma u_add (α β : ℝ) : U (α + β) = cos β • U α + sin β • U (α + π / 2) := by
  ext i; fin_cases i <;> simp [U, unitVec, cos_add, sin_add] <;> ring

lemma eq_norm_perp (w : Plane) (α : ℝ)
    (h0 : ⟪w, U α⟫ = 0) (h1 : 0 ≤ ⟪w, U (α + π / 2)⟫) : w = ‖w‖ • U (α + π / 2) := by
  have hw : w = ⟪w, U α⟫ • U α + ⟪w, U (α + π / 2)⟫ • U (α + π / 2) := by
    rw [inner_u, inner_u]
    ext i; fin_cases i <;> simp [U, unitVec, cos_add_pi_div_two, sin_add_pi_div_two]
    · linear_combination -w 0 * sin_sq_add_cos_sq α
    · linear_combination -w 1 * sin_sq_add_cos_sq α
  rw [h0, zero_smul, zero_add] at hw
  conv_rhs => rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, norm_u, mul_one]
  exact hw

lemma cont_u (x : Plane) : Continuous fun θ => ⟪x, U θ⟫ := by simp_rw [inner_u]; fun_prop

lemma int_u (x : Plane) (a b : ℝ) :
    ∫ θ in a..b, ⟪x, U θ⟫ = ⟪x, U (a + π / 2) - U (b + π / 2)⟫ := by
  simp_rw [inner_u]
  rw [integral_add ((continuous_cos.const_mul _).intervalIntegrable _ _)
    ((continuous_sin.const_mul _).intervalIntegrable _ _),
    integral_const_mul, integral_const_mul, integral_cos, integral_sin,
    inner_sub_right, inner_u, inner_u]
  simp [cos_add_pi_div_two, sin_add_pi_div_two]; ring

lemma poly_le_int {n : ℕ} (v : Fin (n + 1) → Plane) (hp : IsConvexPolygon v)
    (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f (2 * π))
    (hle : ∀ i t, ⟪v i, U t⟫ ≤ f t) : polyPerim v ≤ ∫ t in (0 : ℝ)..(2 * π), f t := by
  obtain ⟨θ, hm, hs, hv⟩ := hp
  let α : ℕ → ℝ := fun k => if h : k ≤ n then θ ⟨k, Nat.lt_succ_of_le h⟩ else θ 0 + 2 * π
  let g : Fin (n + 1) → Plane := fun i => U (θ i + π / 2)
  have hg (i : Fin (n + 1)) : U (α ((i : ℕ) + 1) + π / 2) = g (i + 1) := by
    by_cases hi : (i : ℕ) < n
    · have : (i + 1 : Fin (n + 1)) = ⟨(i : ℕ) + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < n + 1)])
      simp [g, α, this, show (i : ℕ) + 1 ≤ n by omega]
    · have : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, show (i : ℕ) = n by omega])
      rw [this]; simp [g, α, show ¬(i : ℕ) + 1 ≤ n by omega, add_right_comm, u_2pi]
  have hperim : polyPerim v = ∑ i : Fin (n + 1), ∫ t in α i..α ((i : ℕ) + 1), ⟪v (i + 1), U t⟫ := by
    have h1 : polyPerim v = ∑ i, ⟪v (i + 1) - v i, g i⟫ := sum_congr rfl fun i _ => by
      rw [(hv i).1, inner_smul_left, real_inner_self_eq_norm_sq, norm_u]; simp
    have h2 : ∑ i, ⟪v (i + 1) - v i, g i⟫ = ∑ i, ⟪v (i + 1), g i - g (i + 1)⟫ := by
      simp_rw [inner_sub_left, inner_sub_right, sum_sub_distrib]
      rw [← Equiv.sum_comp (Equiv.addRight 1) fun i => ⟪v i, g i⟫]; rfl
    rw [h1, h2]
    exact sum_congr rfl fun i _ => by rw [int_u, hg]; simp [g, α, Nat.lt_succ_iff.mp i.isLt]
  have hle' : ∀ i : Fin (n + 1), α i ≤ α ((i : ℕ) + 1) := fun i => by
    dsimp [α]; rw [if_pos (Nat.lt_succ_iff.mp i.isLt)]
    split_ifs with h1
    · exact hm (Fin.mk_le_mk.mpr (Nat.le_succ _))
    · have : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst this; linarith
  calc polyPerim v
      = ∑ i : Fin (n + 1), ∫ t in α i..α ((i : ℕ) + 1), ⟪v (i + 1), U t⟫ := hperim
    _ ≤ ∑ i : Fin (n + 1), ∫ t in α i..α ((i : ℕ) + 1), f t :=
        sum_le_sum fun i _ => integral_mono_on (hle' i) ((cont_u _).intervalIntegrable _ _)
          (hf.intervalIntegrable _ _) fun t _ => hle _ t
    _ = ∑ k ∈ range (n + 1), ∫ t in α k..α (k + 1), f t :=
        Fin.sum_univ_eq_sum_range (fun k => ∫ t in α k..α (k + 1), f t) (n + 1)
    _ = ∫ t in α 0..α (n + 1), f t :=
        sum_integral_adjacent_intervals fun _ _ => hf.intervalIntegrable _ _
    _ = ∫ t in (0 : ℝ)..(2 * π), f t := by simpa [α] using (hper.intervalIntegral_add_eq 0 (θ 0)).symm

noncomputable def tie (a b : Plane) : Finset ℝ :=
  ((Finset.Icc (-2 : ℤ) 3).image fun (k : ℤ) =>
    Complex.arg ⟨(a - b) 0, (a - b) 1⟩ + (2 * (k : ℝ) + 1) * π / 2).filter (· ∈ Set.Icc 0 (2 * π))

lemma mem_tie {a b : Plane} (hab : a ≠ b) {θ : ℝ} (h01 : θ ∈ Set.Icc 0 (2 * π))
    (heq : ⟪a, U θ⟫ = ⟪b, U θ⟫) : θ ∈ tie a b := by
  let z : ℂ := ⟨(a - b) 0, (a - b) 1⟩
  have hz : z ≠ 0 := fun h => hab <| by
    ext i; fin_cases i
    · exact sub_eq_zero.mp (congrArg Complex.re h)
    · exact sub_eq_zero.mp (congrArg Complex.im h)
  have hcos : cos (θ - z.arg) = 0 := (mul_eq_zero.mp <| by
    have h0 : ⟪a - b, U θ⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
    rw [inner_u] at h0
    rw [cos_sub]
    linear_combination h0 + cos θ * Complex.norm_mul_cos_arg z + sin θ * Complex.norm_mul_sin_arg z
    ).resolve_left (norm_ne_zero_iff.mpr hz)
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hcos
  have hpi := pi_pos
  have hlo : (-3 : ℤ) ≤ 2 * k := by
    exact_mod_cast (show (-3 : ℝ) ≤ 2 * k by nlinarith [h01.1, Complex.arg_le_pi z])
  have hhi : 2 * k < (5 : ℤ) := by
    exact_mod_cast (show (2 * k : ℝ) < 5 by nlinarith [h01.2, Complex.neg_pi_lt_arg z])
  simp only [tie, mem_filter, mem_image, Finset.mem_Icc]
  exact ⟨⟨k, ⟨by omega, by omega⟩, by linarith⟩, h01⟩

lemma cont_sup (S : Finset Plane) (hS : S.Nonempty) :
    Continuous fun θ => S.sup' hS fun x => ⟪x, U θ⟫ := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | @insert a S' _ ih =>
    by_cases h' : S'.Nonempty
    · simp_rw [sup'_insert h']; exact (cont_u a).max (ih h')
    · rw [not_nonempty_iff_eq_empty] at h'; subst h'; simpa using cont_u a

lemma poly_of_finset (S : Finset Plane) (hS : S.Nonempty) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane), IsConvexPolygon v ∧ (∀ i, v i ∈ S) ∧
      ∫ t in (0 : ℝ)..(2 * π), S.sup' hS (fun x => ⟪x, U t⟫) = polyPerim v := by
  classical
  let h : ℝ → ℝ := fun θ => S.sup' hS fun x => ⟪x, U θ⟫
  let T : Finset ℝ := ({0, 2 * π} : Finset ℝ) ∪ (S ×ˢ S).biUnion fun p => if p.1 = p.2 then ∅ else tie p.1 p.2
  have hT : ∀ θ ∈ T, θ ∈ Set.Icc 0 (2 * π) := fun θ hθ => by
    simp only [T, mem_union, mem_insert, mem_singleton, mem_biUnion] at hθ
    rcases hθ with (rfl | rfl) | ⟨p, _, hp⟩
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨by positivity, le_rfl⟩
    · split_ifs at hp
      · simp at hp
      · exact (mem_filter.mp hp).2
  have h2 : 2 ≤ T.card := (card_pair (by positivity : (0 : ℝ) ≠ 2 * π)).symm.trans_le
    (card_le_card subset_union_left)
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 2 := ⟨T.card - 2, by omega⟩
  let e : Fin (m + 2) ↪o ℝ := T.orderEmbOfFin hm
  have hmem {x} (hx : x ∈ T) : ∃ j, e j = x := by rwa [← Set.mem_range, T.range_orderEmbOfFin hm]
  have he0 : e 0 = 0 := by
    obtain ⟨j, hj⟩ := hmem (by simp [T] : (0 : ℝ) ∈ T)
    exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j)) (hT _ (T.orderEmbOfFin_mem hm 0)).1
  have hel : e (Fin.last (m + 1)) = 2 * π := by
    obtain ⟨j, hj⟩ := hmem (by simp [T] : 2 * π ∈ T)
    exact le_antisymm (hT _ (T.orderEmbOfFin_mem hm _)).2 (hj ▸ e.monotone (Fin.le_last j))
  have hnoT (i : Fin (m + 1)) {θ} (hθ : θ ∈ Set.Ioo (e i.castSucc) (e i.succ)) (hθT : θ ∈ T) : False := by
    obtain ⟨k, rfl⟩ := hmem hθT
    have h1 := e.lt_iff_lt.mp hθ.1
    have h2 := e.lt_iff_lt.mp hθ.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  choose v hv hmid using fun i : Fin (m + 1) =>
    exists_mem_eq_sup' hS (fun x => ⟪x, U ((e i.castSucc + e i.succ) / 2)⟫)
  have hmax (i : Fin (m + 1)) : ∀ θ ∈ Set.Icc (e i.castSucc) (e i.succ), ⟪v i, U θ⟫ = h θ := by
    have hlt := e.strictMono i.castSucc_lt_succ
    have hIoo : Set.EqOn (fun t => ⟪v i, U t⟫) h (Set.Ioo (e i.castSucc) (e i.succ)) := fun t ht =>
      le_antisymm (le_sup' (fun x => ⟪x, U t⟫) (hv i)) (sup'_le hS _ fun x hx => by
        by_cases hxv : x = v i
        · exact hxv ▸ le_rfl
        · let mid := (e i.castSucc + e i.succ) / 2
          have hm_mem : mid ∈ Set.Ioo (e i.castSucc) (e i.succ) := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
          have hne (s : ℝ) (hs : s ∈ Set.Ioo (e i.castSucc) (e i.succ)) (h0 : ⟪v i - x, U s⟫ = 0) : False :=
            hnoT i hs <| mem_union_right _ <| mem_biUnion.mpr ⟨(v i, x), mem_product.mpr ⟨hv i, hx⟩, by
              rw [if_neg (Ne.symm hxv)]
              exact mem_tie (Ne.symm hxv) ⟨by linarith [he0, e.monotone (Fin.zero_le i.castSucc), hs.1],
                by linarith [hel, e.monotone (Fin.le_last i.succ), hs.2]⟩
                (by rw [inner_sub_left] at h0; linarith)⟩
          have hpos : 0 < ⟪v i - x, U mid⟫ := lt_of_le_of_ne
            (by rw [inner_sub_left, ← hmid i]; exact sub_nonneg.mpr (le_sup' (fun y => ⟪y, U mid⟫) hx))
            fun h0 => hne mid hm_mem h0.symm
          have hnn : 0 ≤ ⟪v i - x, U t⟫ := by
            by_contra hneg; push Not at hneg
            obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (cont_u (v i - x)).continuousOn
              (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hneg.le, hpos.le⟩ :
                (0 : ℝ) ∈ Set.uIcc ⟪v i - x, U t⟫ ⟪v i - x, U mid⟫)
            exact hne s (Set.ordConnected_Ioo.uIcc_subset ht hm_mem hs) hs0
          rw [inner_sub_left] at hnn; linarith)
    exact closure_Ioo hlt.ne ▸ hIoo.closure (cont_u (v i)) (cont_sup S hS)
  have hsh (i : Fin (m + 1)) (t : ℝ) : U (e i.succ + t) = U (e (i + 1).castSucc + t) := by
    by_cases hi : (i : ℕ) < m
    · exact congrArg (fun k => U (e k + t)) <|
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < m + 1)])
    · have hm' : (i : ℕ) = m := by omega
      rw [show i.succ = Fin.last (m + 1) from Fin.ext (by simp [hm']),
        show i + 1 = 0 from Fin.ext (by simp [Fin.val_add, hm']),
        hel, show (0 : Fin (m + 1)).castSucc = 0 from rfl, he0, zero_add, add_comm, u_2pi]
  let θp : Fin (m + 1) → ℝ := fun i => e i.succ
  have hedges (i : Fin (m + 1)) :
      v (i + 1) - v i = dist (v i) (v (i + 1)) • U (θp i + π / 2) ∧
      ∀ j, ⟪v j - v i, U (θp i)⟫ ≤ 0 := by
    have hvi : ⟪v i, U (θp i)⟫ = h (θp i) := hmax i _ ⟨(e.strictMono i.castSucc_lt_succ).le, le_rfl⟩
    have hvi1 : ⟪v (i + 1), U (θp i)⟫ = h (θp i) := by
      have hu := hsh i 0; simp only [add_zero] at hu
      dsimp [θp, h]; simp_rw [hu]; exact hmax (i + 1) _ ⟨le_rfl, (e.strictMono (i + 1).castSucc_lt_succ).le⟩
    have hortho : ⟪v (i + 1) - v i, U (θp i)⟫ = 0 := by rw [inner_sub_left, hvi1, hvi, sub_self]
    have hperp : 0 ≤ ⟪v (i + 1) - v i, U (θp i + π / 2)⟫ := by
      let j := i + 1
      have hlt := e.strictMono j.castSucc_lt_succ
      set ε := min ((e j.succ - e j.castSucc) / 2) (π / 4)
      have hge : 0 ≤ ⟪v j - v i, U (θp i + ε)⟫ := by
        rw [inner_sub_left, show ⟪v j, U (θp i + ε)⟫ = h (θp i + ε) by
          dsimp [θp, h]; simp_rw [hsh i ε]
          exact hmax j _ ⟨by linarith [lt_min (by linarith : 0 < (e j.succ - e j.castSucc) / 2) (by positivity : (0 : ℝ) < π / 4)],
            by linarith [min_le_left ((e j.succ - e j.castSucc) / 2) (π / 4)]⟩]
        exact sub_nonneg.mpr (le_sup' (fun x => ⟪x, U _⟫) (hv i))
      rw [u_add, inner_add_right, inner_smul_right, inner_smul_right, hortho, mul_zero, zero_add] at hge
      exact nonneg_of_mul_nonneg_right hge <| sin_pos_of_pos_of_lt_pi
        (lt_min (by linarith) (by positivity)) (lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos]))
    refine ⟨by have := eq_norm_perp (v (i + 1) - v i) (θp i) hortho hperp; rwa [← dist_eq_norm, dist_comm] at this,
      fun j => by rw [inner_sub_left, hvi]; exact sub_nonpos.mpr (le_sup' (fun x => ⟪x, U _⟫) (hv j))⟩
  refine ⟨m, v, ⟨θp, fun _ _ hij => e.monotone (Fin.succ_le_succ_iff.mpr hij),
    by dsimp [θp]; rw [hel]; linarith [he0, e.monotone (Fin.zero_le (1 : Fin (m + 2)))], hedges⟩, hv, ?_⟩
  let α : ℕ → ℝ := fun k => if hk : k < m + 2 then e ⟨k, hk⟩ else 2 * π
  let f : Fin (m + 1) → Plane := fun i => U (e i.castSucc + π / 2)
  have hαl : α (m + 1) = 2 * π := by dsimp [α]; rw [dif_pos (Nat.lt_succ_self _)]; exact hel
  have hstep : ∫ t in (0 : ℝ)..(2 * π), h t = ∑ i : Fin (m + 1), ⟪v i, f i - f (i + 1)⟫ := by
    rw [show (0 : ℝ) = α 0 by simp [α, he0], ← hαl,
      ← sum_integral_adjacent_intervals fun _ _ => (cont_sup S hS).intervalIntegrable _ _,
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    have hαi : ∫ t in α i..α ((i : ℕ) + 1), h t = ∫ t in e i.castSucc..e i.succ, h t := by
      simp only [α, dif_pos (Nat.lt_succ_of_lt i.isLt), dif_pos (Nat.succ_lt_succ i.isLt)]; rfl
    rw [hαi, integral_congr fun t ht => (hmax i t (Set.uIcc_of_le (e.monotone i.castSucc_le_succ) ▸ ht)).symm,
      int_u, hsh i (π / 2)]
  rw [hstep, show ∑ i, ⟪v i, f i - f (i + 1)⟫ = ∑ i, ⟪v (i + 1) - v i, f (i + 1)⟫ by
    simp_rw [inner_sub_left, inner_sub_right, sum_sub_distrib]
    rw [← Equiv.sum_comp (Equiv.addRight 1) fun i => ⟪v i, f i⟫]; rfl]
  exact sum_congr rfl fun i _ => by
    rw [show f (i + 1) = U (θp i + π / 2) from (hsh i (π / 2)).symm,
      (hedges i).1, inner_smul_left, real_inner_self_eq_norm_sq, norm_u]; simp

lemma perim_le (K₁ K₂ : ConvexBody Plane) (d : ℝ)
    (h : (K₁ : Set Plane) ⊆ (K₂ : Set Plane) + Metric.closedBall 0 d) :
    convexPerim (K₁ : Set Plane) - convexPerim (K₂ : Set Plane) ≤ 2 * π * d := by
  have hne : { p : ℝ | ∃ (n : ℕ) (v : Fin (n + 1) → Plane),
      IsConvexPolygon v ∧ (∀ i, v i ∈ (K₁ : Set Plane)) ∧ p = polyPerim v }.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := K₁.nonempty
    exact ⟨0, 0, fun _ => x₀, ⟨fun _ => 0, monotone_const, by simp [pi_nonneg], fun _ => by simp⟩,
      fun _ => hx₀, by simp [polyPerim]⟩
  have hbdd : BddAbove { p : ℝ | ∃ (n : ℕ) (v : Fin (n + 1) → Plane),
      IsConvexPolygon v ∧ (∀ i, v i ∈ (K₂ : Set Plane)) ∧ p = polyPerim v } := by
    obtain ⟨R, _, hR⟩ := K₂.isBounded.exists_pos_norm_le
    refine ⟨2 * π * R, ?_⟩
    rintro _ ⟨_, v, hp, hv, rfl⟩
    simpa [smul_eq_mul] using poly_le_int v hp (fun _ => R) continuous_const (fun _ => rfl)
      fun i t => (inner_u_le _ _).trans (hR _ (hv i))
  suffices convexPerim (K₁ : Set Plane) ≤ convexPerim (K₂ : Set Plane) + 2 * π * d by linarith
  refine csSup_le hne ?_
  rintro _ ⟨n, v, hp, hv, rfl⟩
  have hnear : ∀ i : Fin (n + 1), ∃ w ∈ (K₂ : Set Plane), ‖v i - w‖ ≤ d := fun i => by
    obtain ⟨y, hy, z, hz, hyz⟩ := Set.mem_add.mp (h (hv i))
    exact ⟨y, hy, by simpa [Metric.mem_closedBall, dist_zero_right, show v i - y = z by rw [← hyz]; abel] using hz⟩
  choose w hwK hwd using hnear
  let S : Finset Plane := univ.image w
  have hS : S.Nonempty := ⟨w 0, mem_image_of_mem _ (mem_univ 0)⟩
  have hle := poly_le_int v hp (fun θ => S.sup' hS (fun x => ⟪x, U θ⟫) + d)
    ((cont_sup S hS).add continuous_const) (fun θ => by simp [u_2pi]) fun i t => by
      have h1 := le_sup' (fun x => ⟪x, U t⟫) (mem_image_of_mem w (mem_univ i))
      have h2 := (inner_u_le (v i - w i) t).trans (hwd i)
      have : ⟪v i, U t⟫ = ⟪w i, U t⟫ + ⟪v i - w i, U t⟫ := by rw [← inner_add_left, add_sub_cancel]
      linarith
  obtain ⟨m, u, hup, huS, huint⟩ := poly_of_finset S hS
  have hu_le : polyPerim u ≤ convexPerim (K₂ : Set Plane) := le_csSup hbdd
    ⟨m, u, hup, fun j => by obtain ⟨i, _, hi⟩ := mem_image.mp (huS j); exact hi ▸ hwK i, rfl⟩
  rw [integral_add ((cont_sup S hS).intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, huint] at hle
  simp only [sub_zero, smul_eq_mul] at hle
  linarith

end OMA.P398178

theorem OMA.solution : type_of% @OMA.S_mo_398178.main := fun K₁ K₂ d _ h₁ h₂ =>
  abs_sub_le_iff.mpr ⟨OMA.P398178.perim_le K₁ K₂ d h₁, OMA.P398178.perim_le K₂ K₁ d h₂⟩
