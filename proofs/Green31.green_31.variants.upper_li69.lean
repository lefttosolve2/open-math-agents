import FormalConjectures.GreensOpenProblems.«31»

namespace G31Li

private lemma sum_ge (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) : D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : s.card + 1 ≤ a := by
      have h1 : s ⊆ Finset.Ico 1 a := fun x hx => Finset.mem_Ico.mpr ⟨hD x (Finset.mem_insert_of_mem hx), hmax x hx⟩
      have h2 := Finset.card_le_card h1; rw [Nat.card_Ico] at h2; have := hD a (Finset.mem_insert_self a s); omega
    have hna : a ∉ s := fun h => (hmax a h).false
    rw [Finset.card_insert_of_notMem hna, Finset.sum_insert hna]
    have := ih fun x hx => hD x (Finset.mem_insert_of_mem hx); nlinarith

private lemma lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNp
  · simp [Finset.subset_empty.mp (by simpa using hA)]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have hr_gt : u < r := by push_cast [r]; exact Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by push_cast [r]; linarith [Nat.floor_le (show 0 ≤ u by positivity)]
  by_cases hkr : k ≤ r
  · linarith [show (k : ℝ) ≤ r from Nat.cast_le.mpr hkr, Real.sqrt_nonneg (N : ℝ)]
  let e := A.orderIsoOfFin rfl
  let a : Fin k → ℕ := fun i => (e i : ℕ)
  have hm : StrictMono a := fun _ _ h => e.strictMono h
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 r).biUnion fun d => (Finset.range (k - d)).image (d, ·)
  let df (p : ℕ × ℕ) : ℕ := if h : p.2 + p.1 < k then a ⟨p.2 + p.1, h⟩ - a ⟨p.2, by omega⟩ else 0
  have hPm {p} (hp : p ∈ P) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    simp only [P, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨d, ⟨h1, h2⟩, j, hj, rfl⟩; exact ⟨h1, h2, by omega⟩
  have hinj : Set.InjOn df (P : Set (ℕ × ℕ)) := by
    rintro ⟨d₁, j₁⟩ h1 ⟨d₂, j₂⟩ h2 heq
    have m1 := hPm (Finset.mem_coe.mp h1); have m2 := hPm (Finset.mem_coe.mp h2)
    simp only [df, dif_pos m1.2.2, dif_pos m2.2.2] at heq
    have hp := Finset.IsSidon.eq_of_tsub hS (e ⟨j₁ + d₁, m1.2.2⟩).2 (e ⟨j₁, by omega⟩).2
      (e ⟨j₂ + d₂, m2.2.2⟩).2 (e ⟨j₂, by omega⟩).2 (hm (Fin.mk_lt_mk.mpr (by omega))) (hm (Fin.mk_lt_mk.mpr (by omega))) heq
    have e1 := congrArg Fin.val (hm.injective hp.1); have e2 := congrArg Fin.val (hm.injective hp.2)
    ext <;> dsimp at e1 e2 ⊢ <;> omega
  have hdisj : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint fun d => (Finset.range (k - d)).image (d, ·) := by
    intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_image] at h1 h2; rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩
    exact hne (congrArg Prod.fst (e1.trans e2.symm))
  have htri : 2 * ∑ d ∈ Finset.Icc 1 r, d = r * (r + 1) := by
    induction r with | zero => simp | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hPc : P.card = r * k - r * (r + 1) / 2 := by
    rw [Finset.card_biUnion hdisj]
    have ht (d) (_ : d ∈ Finset.Icc 1 r) : ((Finset.range (k - d)).image (d, ·)).card = k - d := by
      rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, Finset.card_range]
    rw [Finset.sum_congr rfl ht]
    have h1 : ∑ d ∈ Finset.Icc 1 r, (k - d) + ∑ d ∈ Finset.Icc 1 r, d = r * k := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun d hd => Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hd).2; omega)]
      simp [Nat.card_Icc]
    rw [show r * (r + 1) / 2 = ∑ d ∈ Finset.Icc 1 r, d by omega]; exact Nat.eq_sub_of_add_eq h1
  have hlo : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, df p := by
    have hD := sum_ge (P.image df) fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; have m := hPm hp
      simp only [df, dif_pos m.2.2]; have := hm (Fin.mk_lt_mk.mpr (show p.2 < p.2 + p.1 by omega) : (⟨p.2, by omega⟩ : Fin k) < ⟨p.2 + p.1, m.2.2⟩); omega
    rwa [Finset.card_image_of_injOn hinj, Finset.sum_image (fun x hx y hy => hinj hx hy)] at hD
  have hup : ∑ p ∈ P, df p ≤ (r * (r + 1) / 2) * N := by
    rw [Finset.sum_biUnion hdisj]
    have heach (d) (hd : d ∈ Finset.Icc 1 r) : ∑ p ∈ (Finset.range (k - d)).image (d, ·), df p ≤ d * N := by
      rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h]
      have hdr := (Finset.mem_Icc.mp hd).2
      let a' (i : ℕ) : ℕ := if h : i < k then a ⟨i, h⟩ else 0
      have hadd : ∑ j ∈ Finset.range (k - d), df (d, j) + ∑ j ∈ Finset.range (k - d), a' j = ∑ i ∈ Finset.Ico d k, a' i := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∑ j ∈ Finset.range (k - d), (df (d, j) + a' j) = ∑ j ∈ Finset.range (k - d), a' (j + d) :=
          Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_range] at hj; simp only [df, a', dif_pos (show j + d < k by omega), dif_pos (show j < k by omega)]
            exact Nat.sub_add_cancel (hm.monotone (Fin.mk_le_mk.mpr (by omega)))
        rw [h1]; refine Finset.sum_bij (fun j _ => j + d) (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h => by omega) (fun i hi => ⟨i - d, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩) (fun _ _ => rfl)
      have hs1 : ∑ i ∈ Finset.Ico d k, a' i = ∑ i ∈ Finset.Ico d k ∩ Finset.range (k - d), a' i + ∑ i ∈ Finset.Ico d k \ Finset.range (k - d), a' i :=
        (Finset.sum_inter_add_sum_sdiff _ _ _).symm
      have hs2 : ∑ i ∈ Finset.Ico d k ∩ Finset.range (k - d), a' i ≤ ∑ i ∈ Finset.range (k - d), a' i :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
      have hs3 : ∑ i ∈ Finset.Ico d k \ Finset.range (k - d), a' i ≤ ∑ _i ∈ Finset.Ico (k - d) k, N :=
        (Finset.sum_le_sum_of_subset fun x hx => by simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega).trans <|
          Finset.sum_le_sum fun i hi => by simp only [a', dif_pos (Finset.mem_Ico.mp hi).2]; exact (Finset.mem_Icc.mp (hA (e _).2)).2
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hs3
      rw [show k - (k - d) = d by omega] at hs3
      omega
    calc _ ≤ ∑ d ∈ Finset.Icc 1 r, d * N := Finset.sum_le_sum heach
      _ = (∑ d ∈ Finset.Icc 1 r, d) * N := (Finset.sum_mul _ _ _).symm
      _ = (r * (r + 1) / 2) * N := by congr 1; omega
  have hev : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hP2 : (P.card : ℝ) ^ 2 ≤ (r : ℝ) * (r + 1) * N := by
    have hn : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
      calc _ ≤ 2 * (r * (r + 1) / 2 * N) := by omega
        _ = 2 * (r * (r + 1) / 2) * N := by ring
        _ = r * (r + 1) * N := by rw [Nat.mul_div_cancel' hev]
    have : (P.card : ℝ) * (P.card + 1) ≤ r * (r + 1) * N := by exact_mod_cast hn
    nlinarith [show (0 : ℝ) ≤ P.card from Nat.cast_nonneg _]
  have hPr : (P.card : ℝ) = r * k - r * (r + 1) / 2 := by
    rw [hPc, Nat.cast_sub (Nat.div_le_of_le_mul (by nlinarith [show r + 1 ≤ k by omega])), Nat.cast_div hev (by norm_num)]
    push_cast; ring
  by_contra! hgt
  set s := (N : ℝ).sqrt
  have hu2 : u ^ 2 = s := by dsimp [u, s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNr.le]; norm_num
  have hs2 : s ^ 2 = N := Real.sq_sqrt hNr.le
  have hPgt : (r : ℝ) * (s + u / 2) < P.card := by rw [hPr]; nlinarith [show (0 : ℝ) < r from by positivity]
  have hsq : (r : ℝ) ^ 2 * (N + u * s + u ^ 2 / 4) < (P.card : ℝ) ^ 2 := by
    have : ((r : ℝ) * (s + u / 2)) ^ 2 = (r : ℝ) ^ 2 * (s ^ 2 + u * s + u ^ 2 / 4) := by ring
    rw [hs2] at this; nlinarith [show (0 : ℝ) ≤ r * (s + u / 2) by positivity]
  have hru : (N : ℝ) < r * u * s := by nlinarith [show (N : ℝ) = u * u * s by nlinarith [hu2, hs2], show 0 < u * s by positivity]
  nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity, show (0 : ℝ) < r from by positivity]

end G31Li

theorem OMA.solution : type_of% @Green31.green_31.variants.upper_li69 :=
  ⟨1, Filter.Eventually.of_forall fun N => (Nat.cast_le.mpr <| Finset.sup_le fun B hB =>
    Nat.le_floor <| G31Li.lindstrom N B (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) (Finset.mem_filter.mp hB).2).trans
    (Nat.floor_le (by positivity))⟩
