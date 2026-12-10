import OMAStatements.S_mo_18538
import Mathlib

-- Problem: mo-18538
-- Upstream: https://mathoverflow.net/questions/18538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_18538

open OMA.S_mo_18538

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

noncomputable def dimQ (S : Submodule K V) : ℚ := Module.finrank K S

lemma dimQ_pos {S : Submodule K V} (h : S ≠ ⊥) : 0 < dimQ S := by
  have hn : Module.finrank K S ≠ 0 := fun he => h (Submodule.finrank_eq_zero.mp he)
  unfold dimQ
  exact_mod_cast Nat.pos_of_ne_zero hn

lemma dimQ_mono {S T : Submodule K V} (h : S ≤ T) : dimQ S ≤ dimQ T := by
  unfold dimQ
  exact_mod_cast Submodule.finrank_mono h

lemma dimQ_eq {S T : Submodule K V} (h : S ≤ T) (he : dimQ S = dimQ T) : S = T := by
  apply Submodule.eq_of_le_of_finrank_le h
  unfold dimQ at he
  exact_mod_cast he.ge

omit [Module.Finite K V] in
lemma dimQ_bot : dimQ (⊥ : Submodule K V) = 0 := by
  simp [dimQ]

omit [Module.Finite K V] in
lemma dimQ_top : dimQ (⊤ : Submodule K V) = Module.finrank K V := by
  simp [dimQ]

def gaps (d : ℚ → ℚ) (a : ℚ) : List ℚ → ℚ
  | [] => 0
  | b :: bs => (b - a) * d b + gaps d b bs

omit [Module.Finite K V] in
lemma deg_gaps (F : ℚ → Submodule K V) (a : ℚ) (as : List ℚ) :
    filDeg F (a :: as) = a * dimQ (F a) + gaps (fun q => dimQ (F q)) a as := by
  induction as generalizing a with
  | nil => simp [filDeg, gaps, dimQ]
  | cons b bs ih =>
    simp only [filDeg, gaps, ih]
    unfold dimQ
    ring

lemma gaps_add (d e : ℚ → ℚ) (a : ℚ) (as : List ℚ) :
    gaps (fun q => d q + e q) a as = gaps d a as + gaps e a as := by
  induction as generalizing a with
  | nil => simp [gaps]
  | cons b bs ih => simp only [gaps, ih]; ring

lemma gaps_mul (d : ℚ → ℚ) (r a : ℚ) (as : List ℚ) :
    gaps (fun q => r * d q) a as = r * gaps d a as := by
  induction as generalizing a with
  | nil => simp [gaps]
  | cons b bs ih => simp only [gaps, ih]; ring

lemma gaps_shift (d : ℚ → ℚ) (c a : ℚ) (as : List ℚ) :
    gaps (fun q => d (q - c)) (a + c) (as.map (· + c)) = gaps d a as := by
  induction as generalizing a with
  | nil => simp [gaps]
  | cons b bs ih =>
    simp only [List.map_cons, gaps, add_sub_cancel_right, ih]
    ring

lemma gaps_le (d e : ℚ → ℚ) (a : ℚ) (as : List ℚ)
    (hs : (a :: as).Pairwise (· < ·)) (hle : ∀ q ∈ as, d q ≤ e q) :
    gaps d a as ≤ gaps e a as := by
  induction as generalizing a with
  | nil => simp [gaps]
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    have ht := ih b (List.pairwise_cons.mp hs).2 (fun q hq => hle q (by simp [hq]))
    have hb := hle b (by simp)
    simp only [gaps]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by linarith)) ht

lemma gaps_eq_pointwise (d e : ℚ → ℚ) (a : ℚ) (as : List ℚ)
    (hs : (a :: as).Pairwise (· < ·)) (hle : ∀ q ∈ as, d q ≤ e q)
    (he : gaps d a as = gaps e a as) : ∀ q ∈ as, d q = e q := by
  induction as generalizing a with
  | nil => simp
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    have hs' := (List.pairwise_cons.mp hs).2
    have hl' : ∀ q ∈ bs, d q ≤ e q := fun q hq => hle q (by simp [hq])
    have ht := gaps_le d e b bs hs' hl'
    have hb := hle b (by simp)
    simp only [gaps] at he
    have hb' : d b = e b := by
      by_contra hn
      have hlt := lt_of_le_of_ne hb hn
      have := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hab)
      linarith
    rw [hb'] at he
    have he' : gaps d b bs = gaps e b bs := by linarith
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb'
    · exact ih b hs' hl' he' q hq

lemma gaps_congr (d e : ℚ → ℚ) (a : ℚ) (as : List ℚ)
    (h : ∀ q ∈ as, d q = e q) : gaps d a as = gaps e a as := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [gaps, h b (by simp : b ∈ b :: bs)]
    rw [ih b (fun q hq => h q (by simp [hq]))]

omit [Module.Finite K V] in
lemma singleSlope (F : ℚ → Submodule K V) (S : Submodule K V) (qs : List ℚ) :
    multiSlope S [F] qs = filDeg (subFil S F) qs / dimQ S := by
  simp [multiSlope, multiDeg, dimQ]

lemma shift_one (F : ℚ → Submodule K V) (a : ℚ) (as : List ℚ) (c : ℚ)
    (h : F a = ⊤) (S : Submodule K V) (hS : S ≠ ⊥) :
    multiSlope S [shiftFil c F] ((a :: as).map (· + c)) =
      multiSlope S [F] (a :: as) + c := by
  rw [singleSlope, singleSlope, List.map_cons, deg_gaps, deg_gaps]
  have hd : dimQ S ≠ 0 := ne_of_gt (dimQ_pos hS)
  have hf : subFil S (shiftFil c F) = fun q => subFil S F (q - c) := rfl
  rw [hf]
  rw [gaps_shift (fun q => dimQ (subFil S F q)) c a as]
  simp only [add_sub_cancel_right, subFil, h, inf_top_eq]
  field_simp
  ring

lemma part1 (F : ℚ → Submodule K V) (qs : List ℚ) (c : ℚ)
    (hn : 0 < Module.finrank K V) (hne : qs ≠ []) (hv : IsValidFil F qs) :
    multiSlope ⊤ [shiftFil c F] (qs.map (· + c)) = multiSlope ⊤ [F] qs + c ∧
    (IsSemistable [shiftFil c F] (qs.map (· + c)) ↔ IsSemistable [F] qs) := by
  cases qs with
  | nil => contradiction
  | cons a as =>
    have ht : (⊤ : Submodule K V) ≠ ⊥ := by
      intro h
      have : dimQ (⊤ : Submodule K V) = 0 := by rw [h, dimQ_bot]
      rw [dimQ_top] at this
      exact (by exact_mod_cast hn.ne' : (Module.finrank K V : ℚ) ≠ 0) this
    have hs := shift_one F a as c (hv.2.2 a rfl)
    refine ⟨hs ⊤ ht, ?_⟩
    unfold IsSemistable
    constructor <;> intro H S hS
    · have hh := H S hS
      rw [hs S hS, hs ⊤ ht] at hh
      linarith
    · rw [hs S hS, hs ⊤ ht]
      linarith [H S hS]


lemma gaps_zero (a : ℚ) (as : List ℚ) : gaps (fun _ => 0) a as = 0 := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => simp [gaps, ih]

lemma gaps_step (a c : ℚ) (as : List ℚ)
    (hs : (a :: as).Pairwise (· < ·)) (hc : c ∈ a :: as) :
    gaps (fun q => if q ≤ c then 1 else 0) a as = c - a := by
  induction as generalizing a with
  | nil =>
    simp at hc
    simp [hc, gaps]
  | cons b bs ih =>
    have hpair := List.pairwise_cons.mp hs
    have hab := hpair.1 b (by simp)
    have hbs := List.pairwise_cons.mp hpair.2
    by_cases hb : b ≤ c
    · have hc' : c ∈ b :: bs := by
        rcases List.mem_cons.mp hc with he | hm
        · linarith
        · exact hm
      simp only [gaps, if_pos hb, mul_one, ih b hpair.2 hc']
      ring
    · have hlt := lt_of_not_ge hb
      have he : c = a := by
        rcases List.mem_cons.mp hc with he | hm
        · exact he
        · rcases List.mem_cons.mp hm with he | hm'
          · linarith
          · have := hbs.1 c hm'
            linarith
      have hz : gaps (fun q => if q ≤ c then 1 else 0) b bs = 0 := by
        calc
          _ = gaps (fun _ => 0) b bs := by
            apply gaps_congr
            intro q hq
            have := hbs.1 q hq
            have hnot : ¬ q ≤ c := by linarith
            simp [hnot]
          _ = 0 := gaps_zero b bs
      simp only [gaps, if_neg hb, mul_zero, hz, add_zero]
      rw [he, sub_self]

omit [Module.Finite K V] in
lemma last_nonzero (F : ℚ → Submodule K V) (qs : List ℚ)
    (hex : ∃ q ∈ qs, F q ≠ ⊥) (hs : qs.Pairwise (· < ·)) :
    ∃ q ∈ qs, F q ≠ ⊥ ∧ ∀ p ∈ qs, q < p → F p = ⊥ := by
  induction qs with
  | nil => simp at hex
  | cons a as ih =>
    by_cases ht : ∃ q ∈ as, F q ≠ ⊥
    · obtain ⟨q, hq, hn, hp⟩ := ih ht (List.pairwise_cons.mp hs).2
      refine ⟨q, by simp [hq], hn, ?_⟩
      intro p hp' hlt
      rcases List.mem_cons.mp hp' with rfl | hp'
      · have := (List.pairwise_cons.mp hs).1 q hq
        linarith
      · exact hp p hp' hlt
    · refine ⟨a, by simp, ?_, ?_⟩
      · obtain ⟨q, hq, hn⟩ := hex
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hn
        · exact (ht ⟨q, hq, hn⟩).elim
      · intro p hp hlt
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (lt_irrefl _ hlt).elim
        · by_contra hn
          exact ht ⟨p, hp, hn⟩

noncomputable def normDim (S : Submodule K V) (F : ℚ → Submodule K V) (q : ℚ) : ℚ :=
  dimQ (S ⊓ F q) / dimQ S

lemma slope_gaps (F : ℚ → Submodule K V) (S : Submodule K V) (a : ℚ) (as : List ℚ)
    (h : F a = ⊤) (hS : S ≠ ⊥) :
    multiSlope S [F] (a :: as) = a + gaps (normDim S F) a as := by
  rw [singleSlope, deg_gaps]
  have hd : dimQ S ≠ 0 := ne_of_gt (dimQ_pos hS)
  simp only [subFil, h, inf_top_eq]
  have he : normDim S F = fun q => (dimQ S)⁻¹ * dimQ (S ⊓ F q) := by
    funext q
    simp [normDim, div_eq_mul_inv, mul_comm]
  rw [he, gaps_mul]
  field_simp

lemma part2 (F : ℚ → Submodule K V) (qs : List ℚ)
    (hn : 0 < Module.finrank K V) (hne : qs ≠ []) (hv : IsValidFil F qs)
    (hsemi : IsSemistable [F] qs) :
    ∃ q0 : ℚ, q0 ∈ qs ∧ multiSlope ⊤ [F] qs = q0 ∧
        (∀ q ∈ qs, q ≤ q0 → F q = ⊤) ∧
        (∀ q ∈ qs, q0 < q → F q = ⊥) := by
  cases qs with
  | nil => contradiction
  | cons a as =>
    have ht : (⊤ : Submodule K V) ≠ ⊥ := by
      intro h
      have : dimQ (⊤ : Submodule K V) = 0 := by rw [h, dimQ_bot]
      rw [dimQ_top] at this
      exact (by exact_mod_cast hn.ne' : (Module.finrank K V : ℚ) ≠ 0) this
    have ha := hv.2.2 a rfl
    obtain ⟨c, hc, hFc, hlater⟩ :=
      last_nonzero F (a :: as) ⟨a, by simp, ha.symm ▸ ht⟩ hv.1
    have hstep : ∀ q ∈ a :: as, normDim (F c) F q = if q ≤ c then 1 else 0 := by
      intro q hq
      unfold normDim
      by_cases hqc : q ≤ c
      · rw [if_pos hqc, inf_eq_left.mpr (hv.2.1 q c hqc), div_self (ne_of_gt (dimQ_pos hFc))]
      · rw [if_neg hqc, hlater q hq (lt_of_not_ge hqc), inf_bot_eq, dimQ_bot, zero_div]
    have hslope : multiSlope (F c) [F] (a :: as) = c := by
      rw [slope_gaps F (F c) a as ha hFc]
      rw [gaps_congr _ _ a as (fun q hq => hstep q (by simp [hq])),
        gaps_step a c as hv.1 hc]
      ring
    have hle : ∀ q ∈ as, normDim ⊤ F q ≤ normDim (F c) F q := by
      intro q hq
      have hq' : q ∈ a :: as := by simp [hq]
      rw [hstep q hq']
      unfold normDim
      simp only [top_inf_eq]
      by_cases hqc : q ≤ c
      · rw [if_pos hqc]
        exact (div_le_iff₀ (dimQ_pos ht)).2 (by simpa using dimQ_mono (le_top : F q ≤ ⊤))
      · rw [if_neg hqc, hlater q hq' (lt_of_not_ge hqc), dimQ_bot, zero_div]
    have hsemi' := hsemi (F c) hFc
    rw [slope_gaps F (F c) a as ha hFc, slope_gaps F ⊤ a as ha ht] at hsemi'
    have hg := gaps_le _ _ a as hv.1 hle
    have he : gaps (normDim ⊤ F) a as = gaps (normDim (F c) F) a as := by linarith
    have heach := gaps_eq_pointwise _ _ a as hv.1 hle he
    refine ⟨c, hc, ?_, ?_, hlater⟩
    · rw [slope_gaps F ⊤ a as ha ht, he, ← slope_gaps F (F c) a as ha hFc, hslope]
    · intro q hq hqc
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha
      · have hh := heach q hq
        rw [hstep q (by simp [hq]), if_pos hqc] at hh
        unfold normDim at hh
        simp only [top_inf_eq] at hh
        apply dimQ_eq le_top
        exact (div_eq_iff (ne_of_gt (dimQ_pos ht))).mp hh |>.trans (one_mul _)


omit [Module.Finite K W] in
lemma rank_null (T : V →ₗ[K] W) :
    dimQ T.ker + dimQ T.range = dimQ (⊤ : Submodule K V) := by
  rw [dimQ_top]
  unfold dimQ
  exact_mod_cast (add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker T)

lemma rank_bound (T : V →ₗ[K] W) (P : Submodule K V) (Q : Submodule K W)
    (h : Submodule.map T P ≤ Q) :
    dimQ P ≤ dimQ (T.ker ⊓ P) + dimQ (T.range ⊓ Q) := by
  let t := T.comp P.subtype
  have hr : t.range = Submodule.map T P := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : t.ker = Submodule.comap P.subtype T.ker := LinearMap.ker_comp P.subtype T
  have hkd : dimQ t.ker = dimQ (T.ker ⊓ P) := by
    unfold dimQ
    rw [hk, ← Submodule.finrank_map_subtype_eq P, Submodule.map_comap_subtype, inf_comm]
  have hrd : dimQ t.range ≤ dimQ (T.range ⊓ Q) := by
    rw [hr]
    apply dimQ_mono
    exact le_inf (by
      rw [← Submodule.map_top]
      exact Submodule.map_mono le_top) h
  have hsum := rank_null t
  rw [hkd, dimQ_top] at hsum
  change _ + _ = dimQ P at hsum
  linarith

lemma fil_bound (T : V →ₗ[K] W) (F : ℚ → Submodule K V) (G : ℚ → Submodule K W)
    (a : ℚ) (as : List ℚ)
    (hs : (a :: as).Pairwise (· < ·)) (hf : F a = ⊤) (hg : G a = ⊤)
    (hm : ∀ q, Submodule.map T (F q) ≤ G q) :
    filDeg (subFil ⊤ F) (a :: as) ≤
      filDeg (subFil T.ker F) (a :: as) + filDeg (subFil T.range G) (a :: as) := by
  simp only [deg_gaps, subFil, top_inf_eq, hf, hg, inf_top_eq]
  have hle := gaps_le (fun q => dimQ (F q))
    (fun q => dimQ (T.ker ⊓ F q) + dimQ (T.range ⊓ G q)) a as hs
    (fun q _ => rank_bound T (F q) (G q) (hm q))
  rw [gaps_add] at hle
  have hsum := rank_null T
  rw [← hsum]
  linarith

lemma multi_bound (T : V →ₗ[K] W) (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W))
    (a : ℚ) (as : List ℚ)
    (hs : (a :: as).Pairwise (· < ·))
    (hf : ∀ F ∈ Fs, F a = ⊤) (hg : ∀ G ∈ Gs, G a = ⊤)
    (hm : List.Forall₂ (fun F G => ∀ q, Submodule.map T (F q) ≤ G q) Fs Gs) :
    multiDeg (Fs.map (subFil ⊤)) (a :: as) ≤
      multiDeg (Fs.map (subFil T.ker)) (a :: as) + multiDeg (Gs.map (subFil T.range)) (a :: as) := by
  induction hm with
  | nil => simp [multiDeg]
  | @cons F G Fs Gs h rest ih =>
    have hi := ih (fun f hf' => hf f (by simp [hf'])) (fun g hg' => hg g (by simp [hg']))
    have hb := fil_bound T F G a as hs (hf F (by simp)) (hg G (by simp)) h
    simp only [List.map_cons, multiDeg, List.sum_cons] at *
    linarith

omit [Module.Finite K V] in
lemma zero_fil (F : ℚ → Submodule K V) (qs : List ℚ) :
    filDeg (subFil ⊥ F) qs = 0 := by
  cases qs with
  | nil => rfl
  | cons a as => simp [deg_gaps, subFil, dimQ_bot, gaps_zero]

omit [Module.Finite K V] in
lemma zero_multi (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) :
    multiDeg (Fs.map (subFil ⊥)) qs = 0 := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    simpa [multiDeg, zero_fil] using ih

lemma slope_mul (S : Submodule K V) (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) :
    multiSlope S Fs qs * dimQ S = multiDeg (Fs.map (subFil S)) qs := by
  by_cases hS : S = ⊥
  · simp [hS, dimQ_bot, zero_multi]
  · exact div_mul_cancel₀ _ (ne_of_gt (dimQ_pos hS))

lemma degree_semistable (Fs : List (ℚ → Submodule K V)) (qs : List ℚ)
    (hsemi : IsSemistable Fs qs) (S : Submodule K V) :
    multiSlope S Fs qs * dimQ S ≤ multiSlope ⊤ Fs qs * dimQ S := by
  by_cases hS : S = ⊥
  · simp [hS, dimQ_bot]
  · exact mul_le_mul_of_nonneg_right (hsemi S hS) (dimQ_pos hS).le

lemma part3 (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W))
    (qs : List ℚ) (T : V →ₗ[K] W)
    (_hnV : 0 < Module.finrank K V) (_hnW : 0 < Module.finrank K W) (hne : qs ≠ [])
    (hf : ∀ F ∈ Fs, IsValidFil F qs) (hg : ∀ G ∈ Gs, IsValidFil G qs)
    (hm : List.Forall₂ (fun F G => ∀ q : ℚ, Submodule.map T (F q) ≤ G q) Fs Gs)
    (hF : IsSemistable Fs qs) (hG : IsSemistable Gs qs) :
    (multiSlope ⊤ Gs qs < multiSlope ⊤ Fs qs → T = 0) ∧
      (multiSlope ⊤ Fs qs = 0 → multiSlope ⊤ Gs qs = 0 →
        (LinearMap.ker T ≠ ⊥ → multiSlope (LinearMap.ker T) Fs qs = 0) ∧
        (LinearMap.range T ≠ ⊥ → multiSlope (LinearMap.range T) Gs qs = 0)) := by
  have hb : multiSlope ⊤ Fs qs * dimQ (⊤ : Submodule K V) ≤
      multiSlope T.ker Fs qs * dimQ T.ker + multiSlope T.range Gs qs * dimQ T.range := by
    rw [slope_mul, slope_mul, slope_mul]
    cases qs with
    | nil => contradiction
    | cons a as =>
      by_cases hFs : Fs = []
      · subst Fs
        cases hm
        simp [multiDeg]
      · obtain ⟨F, hFm⟩ := List.exists_mem_of_ne_nil Fs hFs
        exact multi_bound T Fs Gs a as (hf F hFm).1
          (fun f h => (hf f h).2.2 a rfl) (fun g h => (hg g h).2.2 a rfl) hm
  have hk := degree_semistable Fs qs hF T.ker
  have hr := degree_semistable Gs qs hG T.range
  rw [← rank_null T, mul_add] at hb
  constructor
  · intro hlt
    by_contra hn
    have hne' : T.range ≠ ⊥ := fun hr => hn (LinearMap.range_eq_bot.mp hr)
    have hpos := dimQ_pos hne'
    have hlt' := mul_lt_mul_of_pos_right hlt hpos
    linarith
  · intro hF0 hG0
    rw [hF0, zero_mul] at hk
    rw [hG0, zero_mul] at hr
    rw [hF0, zero_mul, zero_mul, add_zero] at hb
    have hk0 : multiSlope T.ker Fs qs * dimQ T.ker = 0 := by linarith
    have hr0 : multiSlope T.range Gs qs * dimQ T.range = 0 := by linarith
    exact ⟨fun h => (mul_eq_zero.mp hk0).resolve_right (ne_of_gt (dimQ_pos h)),
      fun h => (mul_eq_zero.mp hr0).resolve_right (ne_of_gt (dimQ_pos h))⟩


section Lines

variable (K : Type) [Field K]

lemma dim_two : Module.finrank K (Fin 2 → K) = 2 := by
  simp

lemma lin_ker_one (f : (Fin 2 → K) →ₗ[K] K) (hf : Function.Surjective f) :
    Module.finrank K f.ker = 1 := by
  have hh := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf] at hh
  simp at hh
  omega

lemma line_dim1 : Module.finrank K (line1 K) = 1 := by
  apply lin_ker_one
  intro x
  exact ⟨fun _ => x, rfl⟩

lemma line_dim2 : Module.finrank K (line2 K) = 1 := by
  apply lin_ker_one
  intro x
  exact ⟨fun _ => x, rfl⟩

lemma line_dim3 : Module.finrank K (line3 K) = 1 := by
  apply lin_ker_one
  intro x
  refine ⟨fun i => if i = 0 then x else 0, ?_⟩
  simp [LinearMap.sub_apply]

lemma mem_line1 (x : Fin 2 → K) : x ∈ line1 K ↔ x 1 = 0 := by
  rfl

lemma mem_line2 (x : Fin 2 → K) : x ∈ line2 K ↔ x 0 = 0 := by
  rfl

lemma mem_line3 (x : Fin 2 → K) : x ∈ line3 K ↔ x 0 = x 1 := by
  change x 0 - x 1 = 0 ↔ _
  exact sub_eq_zero

lemma lines12 : line1 K ⊓ line2 K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h1 := (mem_line1 K x).mp hx.1
  have h2 := (mem_line2 K x).mp hx.2
  change x = 0
  funext i
  fin_cases i
  · exact h2
  · exact h1

lemma lines13 : line1 K ⊓ line3 K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h1 := (mem_line1 K x).mp hx.1
  have h3 := (mem_line3 K x).mp hx.2
  change x = 0
  funext i
  fin_cases i
  · exact h3.trans h1
  · exact h1

lemma lines23 : line2 K ⊓ line3 K = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h2 := (mem_line2 K x).mp hx.1
  have h3 := (mem_line3 K x).mp hx.2
  change x = 0
  funext i
  fin_cases i
  · exact h2
  · exact h3.symm.trans h2

lemma inf_pair (S L M : Submodule K (Fin 2 → K)) (h : L ⊓ M = ⊥) :
    Module.finrank K (S ⊓ L : Submodule K (Fin 2 → K)) +
      Module.finrank K (S ⊓ M : Submodule K (Fin 2 → K)) ≤ Module.finrank K S := by
  have hi : (S ⊓ L) ⊓ (S ⊓ M) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← h]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ L) (S ⊓ M)
  rw [hi, Submodule.finrank_eq_zero.mpr rfl, add_zero] at hh
  rw [← hh]
  exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)

lemma line_deg (S L : Submodule K (Fin 2 → K)) :
    filDeg (subFil S (lineFil L)) [-1, 1] = -dimQ S + 2 * dimQ (S ⊓ L) := by
  rw [deg_gaps]
  norm_num [gaps, subFil, lineFil]

lemma slopes2 (S : Submodule K (Fin 2 → K)) :
    multiSlope S [lineFil (line1 K), lineFil (line2 K)] [-1, 1] =
      (-2 * dimQ S + 2 * (dimQ (S ⊓ line1 K) + dimQ (S ⊓ line2 K))) / dimQ S := by
  simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, line_deg]
  change _ / dimQ S = _
  congr 1
  ring

lemma slopes3 (S : Submodule K (Fin 2 → K)) :
    multiSlope S [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)] [-1, 1] =
      (-3 * dimQ S + 2 * (dimQ (S ⊓ line1 K) + dimQ (S ⊓ line2 K) +
        dimQ (S ⊓ line3 K))) / dimQ S := by
  simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, line_deg]
  change _ / dimQ S = _
  congr 1
  ring

lemma part4 :
      let Fs2 := [lineFil (line1 K), lineFil (line2 K)]
      let Fs3 := [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)]
      multiSlope ⊤ Fs2 [-1, 1] = 0 ∧
      IsSemistable Fs2 [-1, 1] ∧
      lineFil (line1 K) 1 ≠ ⊤ ∧ lineFil (line1 K) 1 ≠ ⊥ ∧
      lineFil (line2 K) 1 ≠ ⊤ ∧ lineFil (line2 K) 1 ≠ ⊥ ∧
      multiSlope ⊤ Fs3 [-1, 1] = 0 ∧
      (∀ S : Submodule K (Fin 2 → K), S ≠ ⊥ → S ≠ ⊤ → multiSlope S Fs3 [-1, 1] < 0) := by
  dsimp only
  have hd12 : dimQ (line1 K) = 1 := by simp [dimQ, line_dim1]
  have hd22 : dimQ (line2 K) = 1 := by simp [dimQ, line_dim2]
  have hd32 : dimQ (line3 K) = 1 := by simp [dimQ, line_dim3]
  have htop : dimQ (⊤ : Submodule K (Fin 2 → K)) = 2 := by simp [dimQ_top]
  have h2 : multiSlope ⊤ [lineFil (line1 K), lineFil (line2 K)] [-1, 1] = 0 := by
    rw [slopes2]
    simp only [htop, top_inf_eq, hd12, hd22]
    norm_num
  have h3 : multiSlope ⊤ [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)] [-1, 1] = 0 := by
    rw [slopes3]
    simp only [htop, top_inf_eq, hd12, hd22, hd32]
    norm_num
  have hne (L : Submodule K (Fin 2 → K)) (hL : dimQ L = 1) : L ≠ ⊤ ∧ L ≠ ⊥ := by
    constructor <;> intro h
    · rw [h, htop] at hL
      norm_num at hL
    · rw [h, dimQ_bot] at hL
      norm_num at hL
  have hl1 := hne (line1 K) hd12
  have hl2 := hne (line2 K) hd22
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, h3, ?_⟩
  · intro S hS
    rw [h2, slopes2]
    apply div_nonpos_of_nonpos_of_nonneg _ (dimQ_pos hS).le
    have hb := inf_pair K S (line1 K) (line2 K) (lines12 K)
    have hb' : dimQ (S ⊓ line1 K) + dimQ (S ⊓ line2 K) ≤ dimQ S := by
      unfold dimQ
      exact_mod_cast hb
    linarith
  · simpa [lineFil] using hl1.1
  · simpa only [lineFil, show ¬ (1 : ℚ) ≤ -1 by norm_num, if_false, le_refl, if_true] using hl1.2
  · simpa [lineFil] using hl2.1
  · simpa only [lineFil, show ¬ (1 : ℚ) ≤ -1 by norm_num, if_false, le_refl, if_true] using hl2.2
  · intro S hS hSt
    rw [slopes3]
    apply div_neg_of_neg_of_pos _ (dimQ_pos hS)
    have hs0 : Module.finrank K S ≠ 0 := fun he => hS (Submodule.finrank_eq_zero.mp he)
    have hs2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_top : S ≤ ⊤) hSt)
    have htn : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
      unfold dimQ at htop
      exact_mod_cast htop
    rw [htn] at hs2
    have hs1 : Module.finrank K S = 1 := by omega
    have h12 := inf_pair K S (line1 K) (line2 K) (lines12 K)
    have h13 := inf_pair K S (line1 K) (line3 K) (lines13 K)
    have h23 := inf_pair K S (line2 K) (line3 K) (lines23 K)
    have hh : Module.finrank K (S ⊓ line1 K : Submodule K (Fin 2 → K)) +
      Module.finrank K (S ⊓ line2 K : Submodule K (Fin 2 → K)) +
      Module.finrank K (S ⊓ line3 K : Submodule K (Fin 2 → K)) ≤ 1 := by omega
    have hh' : dimQ (S ⊓ line1 K) + dimQ (S ⊓ line2 K) + dimQ (S ⊓ line3 K) ≤ 1 := by
      unfold dimQ
      exact_mod_cast hh
    have hs' : dimQ S = 1 := by simp [dimQ, hs1]
    linarith

end Lines

end OMA.Aux_mo_18538

theorem OMA.solution : type_of% @OMA.S_mo_18538.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    exact OMA.Aux_mo_18538.part1 _ _ _ ‹_› ‹_› ‹_›
  · intros
    exact OMA.Aux_mo_18538.part2 _ _ ‹_› ‹_› ‹_› ‹_›
  · intros
    exact OMA.Aux_mo_18538.part3 _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  · intro K _
    exact OMA.Aux_mo_18538.part4 K
