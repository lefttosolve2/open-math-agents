import OMAStatements.S_mo_306280

open OMA.S_mo_306280 AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_306280

/-! ### Fourier-Motzkin elimination -/

private abbrev AffIneq (d : ℕ) := (Fin d → ℚ) × ℚ × Bool

private def evalAff {K : Type*} [Field K] {d : ℕ} (v : Fin d → ℚ) (b : ℚ) (x : Fin d → K) : K :=
  (∑ i : Fin d, (v i : K) * x i) + (b : K)

private def evalIneq (K : Type*) [Field K] [LinearOrder K] {d : ℕ}
    (c : AffIneq d) (x : Fin d → K) : Prop :=
  if c.2.2 then 0 < evalAff c.1 c.2.1 x else 0 ≤ evalAff c.1 c.2.1 x

private lemma evalAff_cons {K : Type*} [Field K] {d : ℕ}
    (v : Fin (d + 1) → ℚ) (b : ℚ) (x₀ : K) (x' : Fin d → K) :
    evalAff v b (Fin.cons x₀ x') =
      (v 0 : K) * x₀ + evalAff (fun i => v i.succ) b x' := by
  simp only [evalAff, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma evalIneq_rat_iff_real {d : ℕ} (c : AffIneq d) (x : Fin d → ℚ) :
    evalIneq ℚ c x ↔ evalIneq ℝ c (fun i => (x i : ℝ)) := by
  rcases c with ⟨v, b, s⟩
  have hcast : ((evalAff v b x : ℚ) : ℝ) = evalAff v b (fun i => (x i : ℝ)) := by
    simp [evalAff]
  cases s <;> simp [evalIneq, ← hcast]

private def fmSplit {d : ℕ} (cs : List (AffIneq (d + 1))) :
    List (AffIneq d) × List ((Fin d → ℚ) × ℚ × Bool) × List ((Fin d → ℚ) × ℚ × Bool) :=
  cs.foldr (fun c acc =>
    let c0 := c.1 0
    let tail : Fin d → ℚ := fun i => c.1 i.succ
    if c0 = 0 then
      ((tail, c.2.1, c.2.2) :: acc.1, acc.2.1, acc.2.2)
    else if 0 < c0 then
      let inv := c0⁻¹
      (acc.1, ((fun i => -(inv * tail i)), -(inv * c.2.1), c.2.2) :: acc.2.1, acc.2.2)
    else
      let inv := (-c0)⁻¹
      (acc.1, acc.2.1, ((fun i => inv * tail i), inv * c.2.1, c.2.2) :: acc.2.2)
  ) ([], [], [])

private def fmCombine {d : ℕ} (cs : List (AffIneq (d + 1))) : List (AffIneq d) :=
  let (zs, ls, us) := fmSplit cs
  zs ++ (ls.flatMap fun l => us.map fun u =>
    (fun i => u.1 i - l.1 i, u.2.1 - l.2.1, l.2.2 || u.2.2))

private lemma exists_between_lists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DenselyOrdered K]
    (L U : List (K × Bool))
    (h : ∀ l ∈ L, ∀ u ∈ U, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1) :
    ∃ x : K, (∀ l ∈ L, if l.2 then l.1 < x else l.1 ≤ x) ∧
      (∀ u ∈ U, if u.2 then x < u.1 else x ≤ u.1) := by
  classical
  by_cases hL : L = []
  · subst hL
    by_cases hU : U = []
    · subst hU; exact ⟨0, by simp, by simp⟩
    · let S := (U.map Prod.fst).toFinset
      have hSne : S.Nonempty := by
        cases U with
        | nil => contradiction
        | cons u us =>
          exact ⟨u.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, List.mem_cons_self, rfl⟩)⟩
      let m := S.min' hSne
      refine ⟨m - 1, by simp, fun u hu => ?_⟩
      have hm : m ≤ u.1 :=
        Finset.min'_le S u.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
      cases hu2 : u.2 <;> simp <;> linarith
  · by_cases hU : U = []
    · subst hU
      let S := (L.map Prod.fst).toFinset
      have hSne : S.Nonempty := by
        cases L with
        | nil => contradiction
        | cons l ls =>
          exact ⟨l.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩)⟩
      let M := S.max' hSne
      refine ⟨M + 1, fun l hl => ?_, by simp⟩
      have hM : l.1 ≤ M :=
        Finset.le_max' S l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
      cases hl2 : l.2 <;> simp <;> linarith
    · let SL := (L.map Prod.fst).toFinset
      let SU := (U.map Prod.fst).toFinset
      have hSL : SL.Nonempty := by
        cases L with
        | nil => contradiction
        | cons l ls =>
          exact ⟨l.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩)⟩
      have hSU : SU.Nonempty := by
        cases U with
        | nil => contradiction
        | cons u us =>
          exact ⟨u.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, List.mem_cons_self, rfl⟩)⟩
      let l₀ := SL.max' hSL
      let u₀ := SU.min' hSU
      have hl₀mem : ∃ sl, (l₀, sl) ∈ L := by
        have := Finset.max'_mem SL hSL
        simp only [SL, List.mem_toFinset, List.mem_map, Prod.exists] at this
        obtain ⟨a, b, hab, rfl⟩ := this
        exact ⟨b, hab⟩
      have hu₀mem : ∃ su, (u₀, su) ∈ U := by
        have := Finset.min'_mem SU hSU
        simp only [SU, List.mem_toFinset, List.mem_map, Prod.exists] at this
        obtain ⟨a, b, hab, rfl⟩ := this
        exact ⟨b, hab⟩
      obtain ⟨sl, hsl⟩ := hl₀mem
      obtain ⟨su, hsu⟩ := hu₀mem
      have hlu₀ := h (l₀, sl) hsl (u₀, su) hsu
      by_cases hlt : l₀ < u₀
      · refine ⟨(l₀ + u₀) / 2, fun l hl => ?_, fun u hu => ?_⟩
        · have hlM : l.1 ≤ l₀ :=
            Finset.le_max' SL l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
          cases hl2 : l.2 <;> simp <;> linarith
        · have hum : u₀ ≤ u.1 :=
            Finset.min'_le SU u.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
          cases hu2 : u.2 <;> simp <;> linarith
      · have hle : l₀ ≤ u₀ := by
          cases hsl2 : sl <;> cases hsu2 : su <;> simp [hsl2, hsu2] at hlu₀
          · exact hlu₀
          · exact hlu₀.le
          · exact hlu₀.le
          · exact hlu₀.le
        have heq : l₀ = u₀ := le_antisymm hle (not_lt.mp hlt)
        refine ⟨l₀, fun l hl => ?_, fun u hu => ?_⟩
        · have hlM : l.1 ≤ l₀ :=
            Finset.le_max' SL l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
          rcases lt_or_eq_of_le hlM with hlt' | heq'
          · cases hl2 : l.2 <;> simp <;> linarith
          · have h1 := h l hl (u₀, su) hsu
            cases hl2 : l.2
            · simp [heq']
            · simp [hl2, heq', heq] at h1
        · have hum : u₀ ≤ u.1 :=
            Finset.min'_le SU u.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
          rcases lt_or_eq_of_le hum with hlt' | heq'
          · cases hu2 : u.2 <;> simp <;> linarith
          · have h1 := h (l₀, sl) hsl u hu
            cases hu2 : u.2
            · simp [← heq', heq]
            · simp [hu2, ← heq', heq] at h1

private lemma fmSplit_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (cs : List (AffIneq (d + 1))) (x₀ : K) (x' : Fin d → K) :
    (∀ c ∈ cs, evalIneq K c (Fin.cons x₀ x')) ↔
      (∀ z ∈ (fmSplit cs).1, evalIneq K z x') ∧
      (∀ l ∈ (fmSplit cs).2.1,
        if l.2.2 then evalAff l.1 l.2.1 x' < x₀ else evalAff l.1 l.2.1 x' ≤ x₀) ∧
      (∀ u ∈ (fmSplit cs).2.2,
        if u.2.2 then x₀ < evalAff u.1 u.2.1 x' else x₀ ≤ evalAff u.1 u.2.1 x') := by
  induction cs with
  | nil => simp [fmSplit]
  | cons c cs ih =>
    rcases c with ⟨v, b, s⟩
    simp only [fmSplit, List.foldr_cons]
    split_ifs with h0 hpos
    · have hc : evalIneq K (v, b, s) (Fin.cons x₀ x') ↔
          evalIneq K (fun i => v i.succ, b, s) x' := by
        simp [evalIneq, evalAff_cons, h0]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [hc, ih]
      tauto
    · have hposK : (0 : K) < (v 0 : K) := by exact_mod_cast hpos
      have hc : evalIneq K (v, b, s) (Fin.cons x₀ x') ↔
          if s then evalAff (fun i => -((v 0)⁻¹ * v i.succ)) (-((v 0)⁻¹ * b)) x' < x₀
          else evalAff (fun i => -((v 0)⁻¹ * v i.succ)) (-((v 0)⁻¹ * b)) x' ≤ x₀ := by
        have haff : evalAff (fun i => -((v 0)⁻¹ * v i.succ)) (-((v 0)⁻¹ * b)) x' =
            -((v 0 : K)⁻¹ * evalAff (fun i => v i.succ) b x') := by
          simp only [evalAff, Rat.cast_neg, Rat.cast_mul, Rat.cast_inv, neg_mul,
            Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
          ring
        rw [haff]
        have hmul : evalAff v b (Fin.cons x₀ x') =
            (v 0 : K) * (x₀ - -((v 0 : K)⁻¹ * evalAff (fun i => v i.succ) b x')) := by
          rw [evalAff_cons]
          have hne : (v 0 : K) ≠ 0 := hposK.ne'
          field_simp [hne]
          ring
        rw [evalIneq, hmul]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_nonneg_iff_of_pos_left hposK, sub_nonneg]
        · simp only [↓reduceIte, mul_pos_iff_of_pos_left hposK, sub_pos]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [hc, ih]
      tauto
    · have hneg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have hnegK : (0 : K) < -(v 0 : K) := by
        have : (v 0 : K) < 0 := by exact_mod_cast hneg
        linarith
      have hc : evalIneq K (v, b, s) (Fin.cons x₀ x') ↔
          if s then x₀ < evalAff (fun i => (-v 0)⁻¹ * v i.succ) ((-v 0)⁻¹ * b) x'
          else x₀ ≤ evalAff (fun i => (-v 0)⁻¹ * v i.succ) ((-v 0)⁻¹ * b) x' := by
        have haff : evalAff (fun i => (-v 0)⁻¹ * v i.succ) ((-v 0)⁻¹ * b) x' =
            (-(v 0 : K))⁻¹ * evalAff (fun i => v i.succ) b x' := by
          simp only [evalAff, Rat.cast_mul, Rat.cast_inv, Rat.cast_neg, ← Finset.mul_sum,
            mul_assoc]
          ring
        rw [haff]
        have hmul : evalAff v b (Fin.cons x₀ x') =
            (-(v 0 : K)) * (((-(v 0 : K))⁻¹ * evalAff (fun i => v i.succ) b x') - x₀) := by
          rw [evalAff_cons]
          have hne : (v 0 : K) ≠ 0 := by exact_mod_cast h0
          field_simp [hne]
          ring
        rw [evalIneq, hmul]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_nonneg_iff_of_pos_left hnegK, sub_nonneg]
        · simp only [↓reduceIte, mul_pos_iff_of_pos_left hnegK, sub_pos]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [hc, ih]
      tauto

private lemma fmCombine_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DenselyOrdered K]
    {d : ℕ} (cs : List (AffIneq (d + 1))) (x' : Fin d → K) :
    (∃ x₀ : K, ∀ c ∈ cs, evalIneq K c (Fin.cons x₀ x')) ↔
      (∀ c ∈ fmCombine cs, evalIneq K c x') := by
  have hsub : ∀ (l u : (Fin d → ℚ) × ℚ × Bool),
      evalAff (fun i => u.1 i - l.1 i) (u.2.1 - l.2.1) x' =
        evalAff u.1 u.2.1 x' - evalAff l.1 l.2.1 x' := by
    intro l u
    simp only [evalAff, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  constructor
  · rintro ⟨x₀, hx⟩
    rw [fmSplit_spec] at hx
    rcases hx with ⟨hz, hl, hu⟩
    intro c hc
    simp only [fmCombine, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with hc | ⟨l, hlmem, u, humem, rfl⟩
    · exact hz c hc
    · have hlx := hl l hlmem
      have hux := hu u humem
      rw [evalIneq, hsub]
      cases hl2 : l.2.2 <;> cases hu2 : u.2.2
      · simp only [hl2, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hlx hux ⊢
        linarith
      · simp only [hl2, hu2, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hlx hux ⊢
        linarith
      · simp only [hl2, hu2, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hlx hux ⊢
        linarith
      · simp only [hl2, hu2, Bool.true_or, ↓reduceIte] at hlx hux ⊢
        linarith
  · intro hc
    simp only [fmCombine, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    have hz : ∀ z ∈ (fmSplit cs).1, evalIneq K z x' :=
      fun z hz => hc z (Or.inl hz)
    have hlu : ∀ l ∈ (fmSplit cs).2.1, ∀ u ∈ (fmSplit cs).2.2,
        if l.2.2 || u.2.2 then evalAff l.1 l.2.1 x' < evalAff u.1 u.2.1 x'
        else evalAff l.1 l.2.1 x' ≤ evalAff u.1 u.2.1 x' := by
      intro l hl u hu
      have h1 := hc _ (Or.inr ⟨l, hl, u, hu, rfl⟩)
      rw [evalIneq, hsub] at h1
      cases hl2 : l.2.2 <;> cases hu2 : u.2.2 <;>
        simp only [hl2, hu2, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
        linarith
    obtain ⟨x₀, hxL, hxU⟩ := exists_between_lists
      ((fmSplit cs).2.1.map fun l => (evalAff l.1 l.2.1 x', l.2.2))
      ((fmSplit cs).2.2.map fun u => (evalAff u.1 u.2.1 x', u.2.2))
      (by
        intro a ha b hb
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact hlu l hl u hu)
    refine ⟨x₀, (fmSplit_spec cs x₀ x').mpr ⟨hz, ?_, ?_⟩⟩
    · intro l hl
      exact hxL _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    · intro u hu
      exact hxU _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

private theorem fm_rat_of_real : ∀ {d : ℕ} (cs : List (AffIneq d)),
    (∃ x : Fin d → ℝ, ∀ c ∈ cs, evalIneq ℝ c x) →
    (∃ q : Fin d → ℚ, ∀ c ∈ cs, evalIneq ℚ c q)
  | 0, cs, ⟨x, hx⟩ => by
    refine ⟨fun _ => 0, fun c hc => ?_⟩
    rw [evalIneq_rat_iff_real]
    have h := hx c hc
    have hxeq : (fun i : Fin 0 => ((0 : ℚ) : ℝ)) = x := funext (fun i => Fin.elim0 i)
    rwa [hxeq]
  | d + 1, cs, ⟨x, hx⟩ => by
    have htail : ∀ c ∈ fmCombine cs, evalIneq ℝ c (Fin.tail x) := by
      rw [← fmCombine_iff (K := ℝ)]
      refine ⟨x 0, fun c hc => ?_⟩
      simpa [Fin.cons_self_tail] using hx c hc
    obtain ⟨q', hq'⟩ := fm_rat_of_real (fmCombine cs) ⟨Fin.tail x, htail⟩
    have hq_exists : ∃ q₀ : ℚ, ∀ c ∈ cs, evalIneq ℚ c (Fin.cons q₀ q') :=
      (fmCombine_iff (K := ℚ) cs q').mpr hq'
    obtain ⟨q₀, hq₀⟩ := hq_exists
    exact ⟨Fin.cons q₀ q', hq₀⟩

private lemma fm_int_of_real {d : ℕ} (W S : List (Fin d → ℤ))
    (h : ∃ x : Fin d → ℝ, (∀ w ∈ W, 0 ≤ ∑ i, (w i : ℝ) * x i) ∧
      (∀ s ∈ S, 0 < ∑ i, (s i : ℝ) * x i)) :
    ∃ z : Fin d → ℤ, (∀ w ∈ W, 0 ≤ ∑ i, w i * z i) ∧
      (∀ s ∈ S, 0 < ∑ i, s i * z i) := by
  let cs : List (AffIneq d) :=
    (W.map fun w => (fun i => (w i : ℚ), 0, false)) ++
    (S.map fun s => (fun i => (s i : ℚ), 0, true))
  obtain ⟨x, hxW, hxS⟩ := h
  have hcs : ∃ x : Fin d → ℝ, ∀ c ∈ cs, evalIneq ℝ c x := by
    refine ⟨x, fun c hc => ?_⟩
    simp only [cs, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩
    · simpa [evalIneq, evalAff] using hxW w hw
    · simpa [evalIneq, evalAff] using hxS s hs
  obtain ⟨q, hq⟩ := fm_rat_of_real cs hcs
  let D : ℕ := ∏ i : Fin d, (q i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  have hDq : ∀ i : Fin d, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(q i).num * (k : ℤ), ?_⟩
    have hden0 : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    calc
      (((q i).num * (k : ℤ) : ℤ) : ℚ)
          = ((q i).num : ℚ) * (k : ℚ) := by push_cast; ring
      _ = ((q i).num : ℚ) / ((q i).den : ℚ) * (((q i).den : ℚ) * (k : ℚ)) := by
            field_simp [hden0]
      _ = q i * (D : ℚ) := by
            rw [Rat.num_div_den]
            congr 1
            exact_mod_cast hk.symm
      _ = (D : ℚ) * q i := mul_comm _ _
  choose z hz using hDq
  have hDR : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hDpos
  refine ⟨z, fun w hw => ?_, fun s hs => ?_⟩
  · have hq0 : 0 ≤ ∑ i : Fin d, (w i : ℚ) * q i := by
      have := hq _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
      simpa [evalIneq, evalAff] using this
    have hsum : ((∑ i : Fin d, w i * z i : ℤ) : ℚ) = (D : ℚ) * ∑ i : Fin d, (w i : ℚ) * q i := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz i]
      ring
    exact_mod_cast hsum.symm ▸ mul_nonneg hDR.le hq0
  · have hq0 : 0 < ∑ i : Fin d, (s i : ℚ) * q i := by
      have := hq _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      simpa [evalIneq, evalAff] using this
    have hsum : ((∑ i : Fin d, s i * z i : ℤ) : ℚ) = (D : ℚ) * ∑ i : Fin d, (s i : ℚ) * q i := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz i]
      ring
    exact_mod_cast hsum.symm ▸ mul_pos hDR hq0

/-! ### Closedness and separation of finitely generated cones -/

private lemma mem_cone_iff_exists {d : ℕ} (T : Finset (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ PointedCone.hull ℝ (T : Set (Fin d → ℝ)) ↔
      ∃ c : (Fin d → ℝ) → ℝ, (∀ t ∈ T, 0 ≤ c t) ∧ ∑ t ∈ T, c t • t = x := by
  constructor
  · intro hx
    change x ∈ Submodule.span NNReal (T : Set (Fin d → ℝ)) at hx
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, _, hf⟩ := hx
    refine ⟨fun t => (f t : ℝ), fun t _ => (f t).2, ?_⟩
    simpa [NNReal.smul_def] using hf
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun t ht => ?_
    have hsmul : (⟨c t, hc t ht⟩ : NNReal) • t = c t • t := by simp
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ht)

private lemma caratheodory_cone {d : ℕ} (T : Finset (Fin d → ℝ)) (x : Fin d → ℝ)
    (hx : x ∈ PointedCone.hull ℝ (T : Set (Fin d → ℝ))) :
    ∃ J : Finset (Fin d → ℝ), J ⊆ T ∧
      LinearIndependent ℝ (fun j : J => j.1) ∧
      x ∈ PointedCone.hull ℝ (J : Set (Fin d → ℝ)) := by
  classical
  have aux : ∀ n : ℕ, ∀ I : Finset (Fin d → ℝ), I.card ≤ n →
      I ⊆ T →
      (∃ c : (Fin d → ℝ) → ℝ, (∀ t ∈ I, 0 ≤ c t) ∧ ∑ t ∈ I, c t • t = x) →
      ∃ J : Finset (Fin d → ℝ), J ⊆ T ∧
        LinearIndependent ℝ (fun j : J => j.1) ∧
        x ∈ PointedCone.hull ℝ (J : Set (Fin d → ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro I hcard _ ⟨c, _, hc⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard
      subst hcard
      refine ⟨∅, Finset.empty_subset T, linearIndependent_empty_type, ?_⟩
      simp at hc
      rw [← hc]
      exact zero_mem _
    | succ n ih =>
      intro I hcard hIT ⟨c, hc0, hcx⟩
      by_cases hpos : ∀ t ∈ I, 0 < c t
      · by_cases hli : LinearIndependent ℝ (fun i : I => (i : Fin d → ℝ))
        · exact ⟨I, hIT, hli, (mem_cone_iff_exists I x).mpr ⟨c, hc0, hcx⟩⟩
        · rw [Fintype.linearIndependent_iff] at hli
          push Not at hli
          obtain ⟨α, hαsum, i₀, hi₀⟩ := hli
          obtain ⟨β, hβsum, i₁, hi₁⟩ :
              ∃ β : I → ℝ, (∑ i : I, β i • (i : Fin d → ℝ)) = 0 ∧ ∃ i : I, 0 < β i := by
            rcases lt_or_gt_of_ne hi₀ with hlt | hgt
            · refine ⟨-α, ?_, i₀, by simp; linarith⟩
              simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hαsum, neg_zero]
            · exact ⟨α, hαsum, i₀, hgt⟩
          let posI : Finset I := Finset.univ.filter fun i => 0 < β i
          have hposI : posI.Nonempty := ⟨i₁, by simp [posI, hi₁]⟩
          let ratios := posI.image fun i => c i.1 / β i
          let tmin := ratios.min' (hposI.image _)
          have htmin_mem : tmin ∈ ratios := Finset.min'_mem _ _
          simp only [ratios, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            posI] at htmin_mem
          obtain ⟨imin, himin_pos, himin_eq⟩ := htmin_mem
          have htmin_pos : 0 < tmin := by
            rw [← himin_eq]
            exact div_pos (hpos imin.1 imin.2) himin_pos
          let c' : (Fin d → ℝ) → ℝ := fun t =>
            if ht : t ∈ I then c t - tmin * β ⟨t, ht⟩ else 0
          have hc'0 : ∀ t ∈ I.erase imin.1, 0 ≤ c' t := by
            intro t ht
            have htI : t ∈ I := Finset.mem_of_mem_erase ht
            simp only [c', dif_pos htI]
            by_cases hβt : 0 < β ⟨t, htI⟩
            · have hle : tmin ≤ c t / β ⟨t, htI⟩ :=
                Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨⟨t, htI⟩, by simp [posI, hβt], rfl⟩)
              have hmul : tmin * β ⟨t, htI⟩ ≤ c t := (le_div_iff₀ hβt).mp hle
              linarith
            · have hβle : β ⟨t, htI⟩ ≤ 0 := not_lt.mp hβt
              have : tmin * β ⟨t, htI⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htmin_pos.le hβle
              linarith [hc0 t htI]
          have hc'min : c' imin.1 = 0 := by
            simp only [c', dif_pos imin.2]
            have hne : β imin ≠ 0 := himin_pos.ne'
            rw [← himin_eq]
            field_simp [hne]
            ring
          have hc'sum : ∑ t ∈ I.erase imin.1, c' t • t = x := by
            have h1 : ∑ t ∈ I.erase imin.1, c' t • t = ∑ t ∈ I, c' t • t := by
              rw [← Finset.sum_erase_add I (fun t => c' t • t) imin.2, hc'min, zero_smul, add_zero]
            rw [h1]
            have h2 : ∑ t ∈ I, c' t • t =
                (∑ t ∈ I, c t • t) - tmin • ∑ i : I, β i • (i : Fin d → ℝ) := by
              have hsumI : ∑ t ∈ I, c' t • t =
                  ∑ i : I, (c i.1 - tmin * β i) • (i : Fin d → ℝ) := by
                rw [← Finset.sum_attach I (fun t => c' t • t)]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [c', dif_pos i.2]
              rw [hsumI]
              simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
              congr 1
              exact Finset.sum_attach I (fun t => c t • t)
            rw [h2, hβsum, smul_zero, sub_zero, hcx]
          refine ih (I.erase imin.1) ?_ (Finset.Subset.trans (Finset.erase_subset _ _) hIT)
            ⟨c', hc'0, hc'sum⟩
          have := Finset.card_erase_lt_of_mem imin.2
          omega
      · push Not at hpos
        obtain ⟨t₀, ht₀I, ht₀le⟩ := hpos
        have ht₀0 : c t₀ = 0 := le_antisymm ht₀le (hc0 t₀ ht₀I)
        refine ih (I.erase t₀) ?_ (Finset.Subset.trans (Finset.erase_subset _ _) hIT) ⟨c, ?_, ?_⟩
        · have := Finset.card_erase_lt_of_mem ht₀I
          omega
        · intro t ht
          exact hc0 t (Finset.mem_of_mem_erase ht)
        · rw [← Finset.sum_erase_add I (fun t => c t • t) ht₀I, ht₀0, zero_smul, add_zero] at hcx
          exact hcx
  rw [mem_cone_iff_exists] at hx
  exact aux T.card T le_rfl Finset.Subset.rfl hx

private lemma isClosed_cone_linIndep {d : ℕ} (J : Finset (Fin d → ℝ))
    (hJ : LinearIndependent ℝ (fun j : J => j.1)) :
    IsClosed (PointedCone.hull ℝ (J : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (J : Set (Fin d → ℝ))
  let f : (J → ℝ) →ₗ[ℝ] S :=
    { toFun := fun c => ⟨∑ j : J, c j • (j : Fin d → ℝ),
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span j.2)⟩
      map_add' := fun c₁ c₂ => by
        ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext i; simp [smul_smul, Finset.smul_sum] }
  have hinj : Function.Injective f := by
    intro c₁ c₂ h
    have h0 : ∑ j : J, (c₁ j - c₂ j) • (j : Fin d → ℝ) = 0 := by
      have hv := congrArg Subtype.val h
      simp only [f] at hv
      rw [← sub_eq_zero] at hv
      simpa [sub_smul, Finset.sum_sub_distrib] using hv
    have hcoeff := Fintype.linearIndependent_iff.mp hJ (fun j => c₁ j - c₂ j) h0
    ext j
    exact sub_eq_zero.mp (hcoeff j)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨g, _, hg⟩ := hy
    refine ⟨fun j => g j.1, ?_⟩
    ext i
    simp only [f]
    have hg' : ∑ j : J, g j.1 • (j : Fin d → ℝ) = y := by
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach J (fun j => g j • j)).trans hg
    exact congrFun hg' i
  let e : (J → ℝ) ≃ₗ[ℝ] S := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let ec : (J → ℝ) ≃L[ℝ] S := e.toContinuousLinearEquiv
  let Q : Set (J → ℝ) := {c : J → ℝ | ∀ j, 0 ≤ c j}
  have hQ : IsClosed Q := by
    have : Q = ⋂ j : J, {c : J → ℝ | 0 ≤ c j} := by ext c; simp [Q]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hS_closed : IsClosed (S : Set (Fin d → ℝ)) := Submodule.closed_of_finiteDimensional S
  have hEQ : (PointedCone.hull ℝ (J : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) =
      Subtype.val '' (ec '' Q) := by
    ext x
    simp only [SetLike.mem_coe, mem_cone_iff_exists, Set.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨f (fun j => c j.1), ⟨fun j => c j.1, fun j => hc j.1 j.2, rfl⟩, ?_⟩
      change ∑ j : J, c j.1 • (j : Fin d → ℝ) = ∑ j ∈ J, c j • j
      simpa only [Finset.univ_eq_attach] using Finset.sum_attach J (fun j => c j • j)
    · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
      refine ⟨fun t => if ht : t ∈ J then c ⟨t, ht⟩ else 0, fun t ht => by simpa only [dif_pos ht] using hc ⟨t, ht⟩, ?_⟩
      have hyval : y.1 = ∑ j : J, c j • (j : Fin d → ℝ) := congrArg Subtype.val hy.symm
      rw [hyval, ← Finset.sum_attach J (fun t => (if ht : t ∈ J then c ⟨t, ht⟩ else 0) • t)]
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_congr rfl fun j _ => by simp [j.2]
  rw [hEQ]
  have him : IsClosed (ec '' Q) := (ec.toHomeomorph.isClosed_image).mpr hQ
  exact hS_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp him

private lemma isClosed_cone {d : ℕ} (T : Finset (Fin d → ℝ)) :
    IsClosed (PointedCone.hull ℝ (T : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  classical
  let Js := T.powerset.filter fun (J : Finset (Fin d → ℝ)) =>
    LinearIndependent ℝ (fun j : ↥J => j.1)
  have hEQ : (PointedCone.hull ℝ (T : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) =
      ⋃ J ∈ Js, (PointedCone.hull ℝ (J : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop, Js, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · intro hx
      obtain ⟨J, hJT, hli, hxJ⟩ := caratheodory_cone T x hx
      exact ⟨J, ⟨hJT, hli⟩, hxJ⟩
    · rintro ⟨J, ⟨hJT, _⟩, hxJ⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr hJT) hxJ
  rw [hEQ]
  have hUnion :
      (⋃ J ∈ Js, (PointedCone.hull ℝ (J : Set (Fin d → ℝ)) : Set (Fin d → ℝ))) =
      ⋃ J : ↥Js, (PointedCone.hull ℝ (J.1 : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext x
    simp
  rw [hUnion]
  exact isClosed_iUnion_of_finite fun J => isClosed_cone_linIndep J.1 (Finset.mem_filter.mp J.2).2

private lemma farkas_real {d : ℕ} (T : Finset (Fin d → ℝ)) (u : Fin d → ℝ)
    (hu : u ∉ PointedCone.hull ℝ (T : Set (Fin d → ℝ))) :
    ∃ m : Fin d → ℝ, (∀ t ∈ T, 0 ≤ ∑ i, m i * t i) ∧ (∑ i, m i * u i) < 0 := by
  have hconv : Convex ℝ (PointedCone.hull ℝ (T : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
    (PointedCone.hull ℝ (T : Set (Fin d → ℝ))).convex
  obtain ⟨f, α, hfu, hfb⟩ :=
    geometric_hahn_banach_point_closed hconv (isClosed_cone T) hu
  have hf0 : α < 0 := by simpa using hfb 0 (zero_mem _)
  have hlin : ∀ x : Fin d → ℝ, f x = ∑ i, f (Pi.single i 1) * x i := by
    intro x
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, mul_comm]
  refine ⟨fun i => f (Pi.single i 1), fun t ht => ?_, ?_⟩
  · rw [← hlin t]
    by_contra hneg
    push Not at hneg
    let r : ℝ := (α - 1) / f t
    have hr : 0 ≤ r := div_nonneg_of_nonpos (by linarith) hneg.le
    have hmem : r • t ∈ PointedCone.hull ℝ (T : Set (Fin d → ℝ)) := by
      have hsmul : (⟨r, hr⟩ : NNReal) • t = r • t := by simp
      rw [← hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ht)
    have hbad := hfb (r • t) hmem
    rw [map_smul, smul_eq_mul] at hbad
    have hmul : r * f t = α - 1 := div_mul_cancel₀ _ hneg.ne
    linarith
  · rw [← hlin u]
    linarith

set_option maxHeartbeats 1000000 in
private lemma farkas_int {d : ℕ} (T : Finset (Fin d → ℤ)) (u : Fin d → ℤ)
    (hu : (fun i => (u i : ℝ)) ∉
      PointedCone.hull ℝ ((T.image fun t i => (t i : ℝ)) : Set (Fin d → ℝ))) :
    ∃ m : Fin d → ℤ, (∀ t ∈ T, 0 ≤ ∑ i, m i * t i) ∧ (∑ i, m i * u i) < 0 := by
  let ratCast : (Fin d → ℤ) → (Fin d → ℝ) := fun v i => (v i : ℝ)
  obtain ⟨mR, hmT, hmu⟩ := @farkas_real d (T.image ratCast) (ratCast u) hu
  have hex : ∃ x : Fin d → ℝ, (∀ w ∈ T.toList, 0 ≤ ∑ i, (w i : ℝ) * x i) ∧
      (∀ s ∈ [-u], 0 < ∑ i, (s i : ℝ) * x i) := by
    refine ⟨mR, fun w hw => ?_, fun s hs => ?_⟩
    · have := hmT (ratCast w) (Finset.mem_image.mpr ⟨w, Finset.mem_toList.mp hw, rfl⟩)
      simpa [ratCast, mul_comm] using this
    · simp only [List.mem_singleton] at hs
      subst hs
      have hneg : 0 < ∑ i, ((-u i : ℤ) : ℝ) * mR i := by
        push_cast
        simp only [neg_mul, Finset.sum_neg_distrib]
        linarith [show ∑ i, (u i : ℝ) * mR i < 0 by simpa [ratCast, mul_comm] using hmu]
      exact hneg
  obtain ⟨m, hmW, hmS⟩ := fm_int_of_real T.toList [-u] hex
  refine ⟨m, fun t ht => ?_, ?_⟩
  · simpa [mul_comm] using hmW t (Finset.mem_toList.mpr ht)
  · have hS := hmS (-u) (List.mem_singleton_self _)
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hS
    have hsum : ∑ i, m i * u i = ∑ i, u i * m i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith


/-! ### Integral separation in the given lattice -/

private lemma nonneg_on_hull {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : Set V} (f : Module.Dual ℝ V) (hT : ∀ v ∈ T, 0 ≤ f v) :
    ∀ v ∈ PointedCone.hull ℝ T, 0 ≤ f v := by
  intro v hv
  change v ∈ Submodule.span NNReal T at hv
  induction hv using Submodule.span_induction with
  | mem v hv => exact hT v hv
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_nonneg hx hy
  | smul r x _ hx =>
    change 0 ≤ f ((r : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg r.2 hx

set_option maxHeartbeats 1000000 in
private lemma separate_generator {V : Type} [AddCommGroup V] [Module ℝ V]
    {N : Submodule ℤ V} (hN : IsZStructure N) (T : Finset V)
    (hT : (T : Set V) ⊆ N) (u : V) (huN : u ∈ N)
    (hu : u ∉ PointedCone.hull ℝ (T : Set V)) :
    ∃ m : dualConeMonoid N (PointedCone.hull ℝ (T : Set V)),
      ((m.1 : Module.Dual ℝ V) u) < 0 := by
  classical
  obtain ⟨ι, hι, b, hb⟩ := hN
  letI : Fintype ι := hι
  let d := Fintype.card ι
  let b' : Module.Basis (Fin d) ℝ V := b.reindex (Fintype.equivFin ι)
  let e : V ≃ₗ[ℝ] (Fin d → ℝ) := b'.equivFun
  have hb' : Set.range b' = Set.range b := by
    ext v
    simp [b']
  have hz : ∀ v ∈ N, ∃ z : Fin d → ℤ, ∀ i, e v i = (z i : ℝ) := by
    intro v hv
    rw [hb, ← hb'] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact ⟨fun i => if i = j then 1 else 0, fun i => by
        by_cases h : i = j
        · subst i; simp [e]
        · simp [e, h, Ne.symm h]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, fun i => by simp [hz, hw]⟩
    | smul r x _ hx =>
      obtain ⟨z, hz⟩ := hx
      refine ⟨r • z, fun i => ?_⟩
      rw [map_zsmul]
      simp [hz, zsmul_eq_mul]
  choose z hz using hz
  let T' : Finset (Fin d → ℤ) := T.attach.image (fun v => z v.1 (hT v.2))
  let castCoord : (Fin d → ℤ) → (Fin d → ℝ) := fun q i => (q i : ℝ)
  have hmap : PointedCone.hull ℝ ((T'.image castCoord : Finset _) : Set _) ≤
      (PointedCone.hull ℝ (T : Set V)).map e.toLinearMap := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    exact PointedCone.mem_map.mpr
      ⟨v.1, PointedCone.subset_hull v.2, funext (hz v.1 (hT v.2))⟩
  have hnu : castCoord (z u huN) ∉ PointedCone.hull ℝ ((T'.image castCoord : Finset _) : Set _) := by
    intro h
    obtain ⟨v, hv, he⟩ := PointedCone.mem_map.mp (hmap h)
    have : v = u := e.injective (he.trans (funext (hz u huN)).symm)
    exact hu (this ▸ hv)
  obtain ⟨m, hmT, hmu⟩ := farkas_int T' (z u huN) hnu
  let f : Module.Dual ℝ V :=
    ∑ i : Fin d, (m i : ℝ) • ((LinearMap.proj i).comp e.toLinearMap)
  have hf (v : V) (hv : v ∈ N) : f v = ((∑ i, m i * z v hv i : ℤ) : ℝ) := by
    simp [f, hz v hv]
  have hfN : f ∈ dualZStructure N := fun v hv => ⟨_, hf v hv⟩
  have hfT : ∀ v ∈ (T : Set V), 0 ≤ f v := by
    intro v hv
    have hv' : z v (hT hv) ∈ T' := Finset.mem_image.mpr
      ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
    rw [hf v (hT hv)]
    exact_mod_cast hmT _ hv'
  refine ⟨⟨⟨f, hfN⟩, nonneg_on_hull f hfT⟩, ?_⟩
  change f u < 0
  rw [hf u huN]
  exact_mod_cast hmu

/-! ### Monomial fractions at the prime determined by a nonnegative weight -/

set_option maxHeartbeats 1000000 in
open AddMonoidAlgebra in
private lemma monomial_shift {R M : Type} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [UniqueSums M] (A B : AddSubmonoid M) (hAB : A ≤ B)
    (w : B →+ ℝ) (hw : ∀ b, 0 ≤ w b)
    (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (mapDomainRingHom R (AddSubmonoid.inclusion hAB))))) (b : B) :
    ∃ a a' : A, w (AddSubmonoid.inclusion hAB a) = 0 ∧
      b + AddSubmonoid.inclusion hAB a = AddSubmonoid.inclusion hAB a' := by
  classical
  let i : A →+ B := AddSubmonoid.inclusion hAB
  have hi : Function.Injective i := fun a a' h => Subtype.ext (congrArg (fun b : B => b.val) h)
  let φ := mapDomainRingHom R i
  let F := CommRingCat.ofHom φ
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (α := R)
  letI : J.IsMaximal := hJ
  let K := R ⧸ J
  let q : R →+* K := Ideal.Quotient.mk J
  let red : AddMonoidAlgebra R B →+* AddMonoidAlgebra K B := mapRingHom B q
  -- The weight-zero monomials evaluate to one at the chosen prime.
  let χ : Multiplicative B →* K :=
    { toFun := fun m => if w m.toAdd = 0 then 1 else 0
      map_one' := by simp
      map_mul' := by
        intro x y
        change (if w (x.toAdd + y.toAdd) = 0 then (1 : K) else 0) =
          (if w x.toAdd = 0 then 1 else 0) * (if w y.toAdd = 0 then 1 else 0)
        simp only [map_add]
        by_cases hx : w x.toAdd = 0 <;> by_cases hy : w y.toAdd = 0 <;>
          simp [add_eq_zero_iff_of_nonneg (hw x.toAdd) (hw y.toAdd), hx, hy] }
  let ε : AddMonoidAlgebra K B →+* K :=
    liftNCRingHom (RingHom.id K) χ (fun _ _ => Commute.all _ _)
  let eval := ε.comp red
  let Q : PrimeSpectrum (AddMonoidAlgebra R B) :=
    ⟨RingHom.ker eval, RingHom.ker_isPrime eval⟩
  let P := Q.comap φ
  letI : Q.asIdeal.IsPrime := Q.isPrime
  letI : P.asIdeal.IsPrime := P.isPrime
  let L := Localization.localRingHom P.asIdeal Q.asIdeal φ rfl
  have hL : CommRingCat.ofHom L =
      (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R A)) P).inv ≫ (Spec.map F).stalkMap Q ≫ (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R B)) Q).hom := by
    rw [← Scheme.localRingHom_comp_stalkIso F Q]
    change CommRingCat.ofHom L = (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R A)) P).inv ≫
      ((Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R A)) P).hom ≫ CommRingCat.ofHom L ≫ (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R B)) Q).inv) ≫
      (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R B)) Q).hom
    simp
  have hIso : IsIso ((Spec.map F).stalkMap Q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion (Spec.map F) from h)).2 Q
  let e := @asIso _ _ _ _ ((Spec.map F).stalkMap Q) hIso
  let E := (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R A)) P).symm ≪≫
    e ≪≫ (Spec.stalkIso (CommRingCat.of (AddMonoidAlgebra R B)) Q)
  haveI : IsIso (CommRingCat.ofHom L) := by
    have hE : CommRingCat.ofHom L = E.hom := by
      simpa only [E, e, Iso.trans, Iso.symm, asIso, Category.assoc] using hL
    rw [hE]
    exact E.isIso_hom
  have hs : Function.Surjective L :=
    (asIso (CommRingCat.ofHom L)).commRingCatIsoToRingEquiv.surjective
  let x : AddMonoidAlgebra R B := single b 1
  obtain ⟨z, hz⟩ := hs (algebraMap _ (Localization.AtPrime Q.asIdeal) x)
  obtain ⟨f, g, rfl⟩ := IsLocalization.exists_mk'_eq P.asIdeal.primeCompl z
  let g' : Q.asIdeal.primeCompl := ⟨φ g, g.2⟩
  have hmk : L (IsLocalization.mk' (Localization.AtPrime P.asIdeal) f g) =
      IsLocalization.mk' (Localization.AtPrime Q.asIdeal) (φ f) g' :=
    Localization.localRingHom_mk' P.asIdeal Q.asIdeal φ (by rfl) f g
  rw [hmk] at hz
  have hcross := IsLocalization.mk'_eq_iff_eq_mul.mp hz
  rw [← map_mul] at hcross
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q.asIdeal.primeCompl _).mp hcross
  have ht0 : eval t ≠ 0 := t.2
  have hφg0 : eval (φ g) ≠ 0 := g.2
  have hredt : red t ≠ 0 := fun ht' => ht0 (by
    change ε (red t) = 0
    rw [ht', map_zero])
  letI : UniqueSums B :=
    UniqueSums.of_injective_addHom B.subtype.toAddHom Subtype.val_injective inferInstance
  -- Reducing coefficients to the residue field permits cancellation of the extra denominator.
  have hfrac : red (φ f) = single b (1 : K) * red (φ g) := by
    have ht' := congrArg red ht
    simp only [map_mul] at ht'
    have he := mul_left_cancel₀ hredt ht'
    simpa [x, red] using he
  have hsingle (v : B) (c : K) :
      ε (single v c) = c * (if w v = 0 then (1 : K) else 0) := by
    rw [liftNCRingHom_single]
    rfl
  have hred (y : AddMonoidAlgebra R A) :
      red (φ y) = ∑ a ∈ y.coeff.support, single (i a) (q (y.coeff a)) := by
    have hy : (∑ a ∈ y.coeff.support, single a (y.coeff a)) = y :=
      sum_coeff_single y
    conv_lhs => rw [← hy]
    simp [φ, red, map_sum, mapDomainRingHom_apply, mapDomain_single]
  obtain ⟨a, ha, haw, haq⟩ : ∃ a ∈ g.1.coeff.support, w (i a) = 0 ∧ q (g.1.coeff a) ≠ 0 := by
    by_contra! hnone
    apply hφg0
    change ε (red (φ g)) = 0
    rw [hred, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    rw [hsingle]
    by_cases hw' : w (i a) = 0
    · simp [hw', hnone a ha hw']
    · simp [hw']
  have hcoeff (y : AddMonoidAlgebra R A) (a : A) :
      (red (φ y)).coeff (i a) = q (y.coeff a) := by
    rw [show red = mapRingHom B q from rfl, coeff_mapRingHom]
    congr 1
    exact Finsupp.mapDomain_apply hi _ _
  have hex : (red (φ f)).coeff (b + i a) ≠ 0 := by
    rw [hfrac, coeff_single_mul_add, one_mul, hcoeff]
    exact haq
  have hrange : ∃ a', b + i a = i a' := by
    have hne : (Finsupp.mapDomain i f.coeff) (b + i a) ≠ 0 := by
      intro hz
      apply hex
      rw [show red = mapRingHom B q from rfl, coeff_mapRingHom]
      change q ((Finsupp.mapDomain i f.coeff) (b + i a)) = 0
      rw [hz, map_zero]
    obtain ⟨a', ha'⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hne
    exact ⟨a', ha'.symm⟩
  obtain ⟨a', ha'⟩ := hrange
  exact ⟨a, a', haw, ha'⟩

/-! ### A supporting functional for the face -/

private lemma dualConeMonoid_anti {V : Type} [AddCommGroup V] [Module ℝ V]
    (N : Submodule ℤ V) {τ σ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    dualConeMonoid N σ ≤ dualConeMonoid N τ :=
  fun _ hm v hv => hm v (hτσ hv)

set_option maxHeartbeats 1000000 in
private theorem face_of_toric_open_immersion : type_of% @OMA.S_mo_306280.main := by
  classical
  intro V _ _ _ N hN σ τ hσ _ hτ _ hτσ hOpen
  obtain ⟨S, hS, hσ⟩ := hσ
  obtain ⟨T, hT, hτ⟩ := hτ
  obtain ⟨R, _, _, hOpen⟩ := hOpen
  let A := dualConeMonoid N σ
  let B := dualConeMonoid N τ
  let t : V := ∑ v ∈ T, v
  have hTτ : ∀ v ∈ T, v ∈ τ := by
    intro v hv
    rw [hτ]
    exact PointedCone.subset_hull hv
  have hSσ : ∀ v ∈ S, v ∈ σ := by
    intro v hv
    rw [hσ]
    exact PointedCone.subset_hull hv
  have ht : t ∈ τ := Submodule.sum_mem _ (fun v hv => hTτ v hv)
  let w : B →+ ℝ :=
    { toFun := fun b => (b.1 : Module.Dual ℝ V) t
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hw (b : B) : 0 ≤ w b := b.2 t ht
  letI : Module ℚ (Module.Dual ℝ V) := Module.compHom _ (algebraMap ℚ ℝ)
  letI : UniqueSums (dualZStructure N) :=
    UniqueSums.of_injective_addHom
      (⟨Subtype.val, fun _ _ => rfl⟩ : dualZStructure N →ₙ+ Module.Dual ℝ V)
      Subtype.val_injective inferInstance
  have hsupport (u : V) (hu : u ∈ S) (huτ : u ∉ τ) :
      ∃ a : A, (∀ v ∈ τ, (a.1 : Module.Dual ℝ V) v = 0) ∧
        0 < (a.1 : Module.Dual ℝ V) u := by
    obtain ⟨b₀, hb₀⟩ := separate_generator hN T hT u (hS hu) (by rwa [← hτ])
    let b : B := ⟨b₀.1, by
      change ∀ v ∈ τ, 0 ≤ (b₀.1 : Module.Dual ℝ V) v
      rw [hτ]
      exact b₀.2⟩
    obtain ⟨a, a', ha, ha'⟩ :=
      monomial_shift A B (dualConeMonoid_anti N hτσ) w hw hOpen b
    let f : Module.Dual ℝ V := a.1
    have hf (v : V) (hv : v ∈ τ) : 0 ≤ f v := a.2 v (hτσ hv)
    have hsum : ∑ v ∈ T, f v = 0 := by
      rw [← map_sum]
      exact ha
    have hz (v : V) (hv : v ∈ T) : f v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => hf v (hTτ v hv))).mp hsum v hv
    refine ⟨a, ?_, ?_⟩
    · intro v hv
      apply le_antisymm _ (hf v hv)
      have hneg := nonneg_on_hull (-f) (T := (T : Set V))
        (fun v hv => by change 0 ≤ -f v; rw [hz v hv, neg_zero])
        v (by rwa [← hτ])
      change 0 ≤ -f v at hneg
      linarith
    · have he := congrArg (fun c : B => (c.1 : Module.Dual ℝ V) u) ha'
      change (b.1 : Module.Dual ℝ V) u + f u = (a'.1 : Module.Dual ℝ V) u at he
      have hb : (b.1 : Module.Dual ℝ V) u < 0 := hb₀
      have hp := a'.2 u (hSσ u hu)
      change 0 < f u
      linarith
  -- Summing the supporting functionals exposes the entire face.
  let U := S.filter (fun u => u ∉ τ)
  have hU (u : U) : u.val ∈ S ∧ u.val ∉ τ := Finset.mem_filter.mp u.2
  choose a haτ ha_pos using (fun u : U => hsupport u.1 (hU u).1 (hU u).2)
  let f : Module.Dual ℝ V := ∑ u : U, (a u).1.val
  have hf (v : V) (hv : v ∈ σ) : 0 ≤ f v := by
    simp only [f, LinearMap.sum_apply]
    exact Finset.sum_nonneg (fun u _ => (a u).2 v hv)
  have hfτ (v : V) (hv : v ∈ τ) : f v = 0 := by
    simp only [f, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun u _ => haτ u v hv)
  have hfpos (v : V) (hv : v ∈ S) (hvτ : v ∉ τ) : 0 < f v := by
    let u : U := ⟨v, Finset.mem_filter.mpr ⟨hv, hvτ⟩⟩
    simp only [f, LinearMap.sum_apply]
    exact (ha_pos u).trans_le (Finset.single_le_sum
      (f := fun u' : U => ((a u').1 : Module.Dual ℝ V) v)
      (fun u' _ => (a u').2 v (hSσ v hv)) (Finset.mem_univ u))
  refine ⟨f, hf, Set.ext fun v => ⟨fun hv => ⟨hτσ hv, hfτ v hv⟩, ?_⟩⟩
  rintro ⟨hv, hz⟩
  have hmem : v ∈ PointedCone.hull ℝ (S : Set V) := by rwa [← hσ]
  change v ∈ Submodule.span NNReal (S : Set V) at hmem
  revert hz
  clear hv
  induction hmem using Submodule.span_induction with
  | mem v hv =>
    intro hz
    by_contra hn
    exact (hfpos v hv hn).ne' hz
  | zero => exact fun _ => zero_mem _
  | add x y hx hy ihx ihy =>
    intro hz
    rw [map_add] at hz
    have hxσ : x ∈ σ := by rw [hσ]; exact hx
    have hyσ : y ∈ σ := by rw [hσ]; exact hy
    have hxy := (add_eq_zero_iff_of_nonneg (hf x hxσ) (hf y hyσ)).mp hz
    exact add_mem (ihx hxy.1) (ihy hxy.2)
  | smul r x hx ih =>
    intro hz
    by_cases hr : r = 0
    · simp [hr]
    · change f ((r : ℝ) • x) = 0 at hz
      rw [map_smul, smul_eq_mul] at hz
      have hr' : (r : ℝ) ≠ 0 := fun hn => hr (Subtype.ext hn)
      exact Submodule.smul_mem _ r (ih ((mul_eq_zero.mp hz).resolve_left hr'))

end OMA.P_mo_306280

theorem OMA.solution : type_of% @OMA.S_mo_306280.main :=
  OMA.P_mo_306280.face_of_toric_open_immersion
