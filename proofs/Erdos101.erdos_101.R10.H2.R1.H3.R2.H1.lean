import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2

/-!
# Stereographic projection and generic horizontal shear

We compose stereographic projection `π(u) = (u 0 / (1 - u 2), u 1 / (1 - u 2))` from the North Pole
with a horizontal shear `σ_t(x, y) = (x + t * y, y)`, choosing `t : ℝ` outside the finite set of
values where two projected points collide in first coordinate or a line in `C` becomes vertical
(`n 1 - t * n 0 = 0`). Because `σ_t ∘ π` is injective on `U`, `|S| = |U|` and `Prod.fst` is
injective on `S`. Each affine line `y = a * x + b` pulls back under `σ_t ∘ π` to a canonical
North-Pole plane, preserving the `≤ 4` cap, and each canonical plane `n ∈ C` maps injectively to
the slope-intercept pair `(-n 0 / (n 1 - t * n 0), -n 2 / (n 1 - t * n 0))`, preserving all four
incidences.
-/

namespace StereoShear

open scoped Classical

noncomputable def stereo (u : Fin 3 → ℝ) : ℝ × ℝ :=
  (u 0 / (1 - u 2), u 1 / (1 - u 2))

lemma stereo_inj {u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hu2 : u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (hv2 : v 2 < 1)
    (hEq : stereo u = stereo v) : u = v := by
  have hx : u 0 / (1 - u 2) = v 0 / (1 - v 2) := congrArg Prod.fst hEq
  have hy : u 1 / (1 - u 2) = v 1 / (1 - v 2) := congrArg Prod.snd hEq
  have hdu : 1 - u 2 ≠ 0 := by linarith
  have hdv : 1 - v 2 ≠ 0 := by linarith
  set x : ℝ := u 0 / (1 - u 2)
  set y : ℝ := u 1 / (1 - u 2)
  have hu0 : u 0 = x * (1 - u 2) := (div_eq_iff hdu).mp rfl
  have hu1 : u 1 = y * (1 - u 2) := (div_eq_iff hdu).mp rfl
  have hv0 : v 0 = x * (1 - v 2) := (div_eq_iff hdv).mp hx.symm
  have hv1 : v 1 = y * (1 - v 2) := (div_eq_iff hdv).mp hy.symm
  have hEqU : (1 - u 2) * ((x ^ 2 + y ^ 2 + 1) * u 2 - (x ^ 2 + y ^ 2 - 1)) = 0 := by
    rw [hu0, hu1] at hu
    linear_combination -hu
  have hEqV : (1 - v 2) * ((x ^ 2 + y ^ 2 + 1) * v 2 - (x ^ 2 + y ^ 2 - 1)) = 0 := by
    rw [hv0, hv1] at hv
    linear_combination -hv
  have hU2 : (x ^ 2 + y ^ 2 + 1) * u 2 = x ^ 2 + y ^ 2 - 1 := by
    have := (mul_eq_zero.mp hEqU).resolve_left hdu
    linarith
  have hV2 : (x ^ 2 + y ^ 2 + 1) * v 2 = x ^ 2 + y ^ 2 - 1 := by
    have := (mul_eq_zero.mp hEqV).resolve_left hdv
    linarith
  have hden : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  have huv2 : u 2 = v 2 := mul_left_cancel₀ hden (hU2.trans hV2.symm)
  have huv0 : u 0 = v 0 := by rw [hu0, hv0, huv2]
  have huv1 : u 1 = v 1 := by rw [hu1, hv1, huv2]
  ext i
  fin_cases i
  · exact huv0
  · exact huv1
  · exact huv2

lemma stereo_inc {u n : Fin 3 → ℝ} (hu2 : u 2 < 1) :
    n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ↔
      n 0 * (stereo u).1 + n 1 * (stereo u).2 + n 2 = 0 := by
  have hdu : 1 - u 2 ≠ 0 := by linarith
  dsimp [stereo]
  constructor
  · intro h; field_simp [hdu]; linarith
  · intro h; field_simp [hdu] at h; linarith

lemma card_image_filter_eq {α β : Type*} (A : Finset α) (Φ : α → β)
    (hΦ : Set.InjOn Φ (A : Set α)) (Q : β → Prop) [DecidablePred Q] :
    ((A.image Φ).filter Q).card = (A.filter (fun x => Q (Φ x))).card := by
  rw [Finset.filter_image]
  exact Finset.card_image_of_injOn (hΦ.mono (Finset.filter_subset _ _))

end StereoShear

open StereoShear in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H1 := by
  intro U C hU hcap hC
  let Bad1 : Finset ℝ :=
    (U ×ˢ U).image (fun uv => ((stereo uv.2).1 - (stereo uv.1).1) / ((stereo uv.1).2 - (stereo uv.2).2))
  let Bad2 : Finset ℝ := C.image (fun n => n 1 / n 0)
  let Bad : Finset ℝ := Bad1 ∪ Bad2
  let t : ℝ := if h : Bad.Nonempty then Bad.max' h + 1 else 0
  have ht_not : t ∉ Bad := by
    dsimp only [t]
    split_ifs with h
    · intro hmem
      have hle : Bad.max' h + 1 ≤ Bad.max' h := Finset.le_max' Bad _ hmem
      linarith
    · intro hmem
      exact h ⟨0, hmem⟩
  have ht_not1 : t ∉ Bad1 := fun h => ht_not (Finset.mem_union_left _ h)
  have ht_not2 : t ∉ Bad2 := fun h => ht_not (Finset.mem_union_right _ h)
  let Φ (u : Fin 3 → ℝ) : ℝ × ℝ := ((stereo u).1 + t * (stereo u).2, (stereo u).2)
  have hΦ_inj : Set.InjOn Φ (U : Set (Fin 3 → ℝ)) := by
    intro u hu v hv hEq
    dsimp only [Φ] at hEq
    have h2 : (stereo u).2 = (stereo v).2 := (Prod.mk.inj hEq).2
    have h1 : (stereo u).1 + t * (stereo u).2 = (stereo v).1 + t * (stereo v).2 :=
      (Prod.mk.inj hEq).1
    have h1' : (stereo u).1 = (stereo v).1 := by rw [h2] at h1; linarith
    have hsEq : stereo u = stereo v := Prod.ext h1' h2
    have hu' := hU u (Finset.mem_coe.mp hu)
    have hv' := hU v (Finset.mem_coe.mp hv)
    exact stereo_inj hu'.1 hu'.2 hv'.1 hv'.2 hsEq
  let S : Finset (ℝ × ℝ) := U.image Φ
  have hS_card : S.card = U.card := Finset.card_image_of_injOn hΦ_inj
  have hS_filter : ∀ (Q : ℝ × ℝ → Prop) [DecidablePred Q],
      (S.filter Q).card = (U.filter (fun u => Q (Φ u))).card := by
    intro Q _
    dsimp only [S]
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hΦ_inj.mono (Finset.filter_subset _ _))
  have hS_fst_inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
    intro p hp q hq hfst
    obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    by_cases hy : (stereo u).2 = (stereo v).2
    · have h1 : (stereo u).1 = (stereo v).1 := by
        have hfst' : (stereo u).1 + t * (stereo u).2 = (stereo v).1 + t * (stereo v).2 := hfst
        rw [hy] at hfst'; linarith
      have huv : u = v := stereo_inj (hU u huU).1 (hU u huU).2 (hU v hvU).1 (hU v hvU).2 (Prod.ext h1 hy)
      rw [huv]
    · exfalso
      apply ht_not1
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huU, hvU⟩, ?_⟩
      have hdy : (stereo u).2 - (stereo v).2 ≠ 0 := sub_ne_zero.mpr hy
      have hfst' : (stereo u).1 + t * (stereo u).2 = (stereo v).1 + t * (stereo v).2 := hfst
      exact (div_eq_iff hdy).mpr (by linarith)
  have hS_cap : ∀ a b : ℝ, (S.filter (fun p => p.2 = a * p.1 + b)).card ≤ 4 := by
    intro a b
    rw [hS_filter]
    let B : ℝ := a * t - 1
    have hAB_pos : 0 < a ^ 2 + B ^ 2 := by
      by_cases ha : a = 0
      · have hB : B = -1 := by dsimp [B]; rw [ha]; ring
        rw [ha, hB]; norm_num
      · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        nlinarith [sq_nonneg B]
    let r : ℝ := Real.sqrt (a ^ 2 + B ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hAB_pos
    have hr_sq : r ^ 2 = a ^ 2 + B ^ 2 := Real.sq_sqrt hAB_pos.le
    let sg : ℝ := if 0 < a then 1 else -1
    have hsg_ne : sg ≠ 0 := by dsimp [sg]; split_ifs <;> norm_num
    have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    let n : Fin 3 → ℝ := ![sg * a / r, sg * B / r, sg * b / r]
    have hn_unit : n 0 ^ 2 + n 1 ^ 2 = 1 := by
      dsimp [n]
      have h1 : (sg * a / r) ^ 2 + (sg * B / r) ^ 2 = sg ^ 2 * (a ^ 2 + B ^ 2) / r ^ 2 := by ring
      rw [h1, hsg_sq, one_mul, hr_sq, div_self hAB_pos.ne']
    have hn_sign : 0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1) := by
      dsimp [n]
      rcases lt_trichotomy a 0 with ha | ha | ha
      · left
        have hsg_val : sg = -1 := by dsimp [sg]; rw [if_neg (not_lt.mpr ha.le)]
        rw [hsg_val]
        exact div_pos (by linarith) hr_pos
      · right
        have hsg_val : sg = -1 := by dsimp [sg]; rw [if_neg (by linarith)]
        have hB : B = -1 := by dsimp [B]; rw [ha]; ring
        rw [ha, hsg_val, hB]
        exact ⟨by simp, div_pos (by norm_num) hr_pos⟩
      · left
        have hsg_val : sg = 1 := by dsimp [sg]; rw [if_pos ha]
        rw [hsg_val]
        exact div_pos (by linarith) hr_pos
    have hfilter_eq :
        U.filter (fun u => (Φ u).2 = a * (Φ u).1 + b) =
        U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      refine Finset.filter_congr fun u hu => ?_
      rw [stereo_inc (hU u hu).2]
      have hn0 : n 0 = sg * a / r := rfl
      have hn1 : n 1 = sg * B / r := rfl
      have hn2 : n 2 = sg * b / r := rfl
      rw [hn0, hn1, hn2]
      dsimp only [Φ, B]
      have hsr_ne : sg / r ≠ 0 := div_ne_zero hsg_ne hr_pos.ne'
      have hlin : sg * a / r * (stereo u).1 + sg * (a * t - 1) / r * (stereo u).2 + sg * b / r =
          (sg / r) * (a * ((stereo u).1 + t * (stereo u).2) + b - (stereo u).2) := by ring
      rw [hlin, mul_eq_zero]
      constructor
      · intro h; right; linarith
      · rintro (h | h)
        · exact absurd h hsr_ne
        · linarith
    rw [hfilter_eq]
    exact hcap n ⟨hn_unit, hn_sign⟩
  -- Map canonical planes in C to slope-intercept pairs in L
  have hC_den : ∀ n ∈ C, n 1 - t * n 0 ≠ 0 := by
    intro n hn hzero
    have hsign := (hC n hn).1.2
    by_cases hn0 : n 0 = 0
    · rw [hn0] at hsign hzero
      rcases hsign with hlt | ⟨_, hpos⟩
      · linarith
      · linarith
    · apply ht_not2
      refine Finset.mem_image.mpr ⟨n, hn, ?_⟩
      exact (div_eq_iff hn0).mpr (by linarith)
  let Ψ (n : Fin 3 → ℝ) : ℝ × ℝ := (-n 0 / (n 1 - t * n 0), -n 2 / (n 1 - t * n 0))
  have hΨ_inc : ∀ n ∈ C, ∀ u ∈ U,
      (Φ u).2 = (Ψ n).1 * (Φ u).1 + (Ψ n).2 ↔
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 := by
    intro n hn u hu
    have hden : n 1 - t * n 0 ≠ 0 := hC_den n hn
    rw [stereo_inc (hU u hu).2]
    dsimp only [Φ, Ψ]
    constructor
    · intro h
      have hm := congrArg (fun z => (n 1 - t * n 0) * z) h
      have hL : (n 1 - t * n 0) * (-n 0 / (n 1 - t * n 0) * ((stereo u).1 + t * (stereo u).2) +
          -n 2 / (n 1 - t * n 0)) =
          -n 0 * ((stereo u).1 + t * (stereo u).2) - n 2 := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
        ring
      linarith
    · intro h
      apply mul_left_cancel₀ hden
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
      linarith
  have hΨ_inj : Set.InjOn Ψ (C : Set (Fin 3 → ℝ)) := by
    intro n hn m hm hEq
    have hnC : n ∈ C := Finset.mem_coe.mp hn
    have hmC : m ∈ C := Finset.mem_coe.mp hm
    have hdn : n 1 - t * n 0 ≠ 0 := hC_den n hnC
    have hdm : m 1 - t * m 0 ≠ 0 := hC_den m hmC
    have h1 : -n 0 / (n 1 - t * n 0) = -m 0 / (m 1 - t * m 0) := congrArg Prod.fst hEq
    have h2 : -n 2 / (n 1 - t * n 0) = -m 2 / (m 1 - t * m 0) := congrArg Prod.snd hEq
    let lam : ℝ := (n 1 - t * n 0) / (m 1 - t * m 0)
    have hsub : n 1 - t * n 0 = lam * (m 1 - t * m 0) := (div_mul_cancel₀ _ hdm).symm
    have hn0 : n 0 = lam * m 0 := by
      have hm1 := congrArg (fun z => (n 1 - t * n 0) * z) h1
      have hL : (n 1 - t * n 0) * (-n 0 / (n 1 - t * n 0)) = -n 0 := mul_div_cancel₀ _ hdn
      have hR : (n 1 - t * n 0) * (-m 0 / (m 1 - t * m 0)) = -(lam * m 0) := by
        dsimp [lam]; ring
      linarith
    have hn2 : n 2 = lam * m 2 := by
      have hm2 := congrArg (fun z => (n 1 - t * n 0) * z) h2
      have hL : (n 1 - t * n 0) * (-n 2 / (n 1 - t * n 0)) = -n 2 := mul_div_cancel₀ _ hdn
      have hR : (n 1 - t * n 0) * (-m 2 / (m 1 - t * m 0)) = -(lam * m 2) := by
        dsimp [lam]; ring
      linarith
    have hn1 : n 1 = lam * m 1 := by
      rw [hn0] at hsub
      linarith
    have hlam_sq : lam ^ 2 = 1 := by
      have hu1 := (hC n hnC).1.1
      have hu2 := (hC m hmC).1.1
      rw [hn0, hn1] at hu1
      nlinarith
    have hlam_eq : lam = 1 := by
      have hor : lam = 1 ∨ lam = -1 := sq_eq_one_iff.mp hlam_sq
      rcases hor with hpos | hneg
      · exact hpos
      · exfalso
        have hsn := (hC n hnC).1.2
        have hsm := (hC m hmC).1.2
        rw [hneg] at hn0 hn1
        rcases hsm with hm0 | ⟨hm0, hm1⟩
        · rcases hsn with hn0' | ⟨hn0', _⟩ <;> linarith
        · rcases hsn with hn0' | ⟨_, hn1'⟩ <;> linarith
    rw [hlam_eq, one_mul] at hn0 hn1 hn2
    ext i
    fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2
  let L : Finset (ℝ × ℝ) := C.image Ψ
  have hL_card : L.card = C.card := Finset.card_image_of_injOn hΨ_inj
  have hL4 : ∀ l ∈ L, (S.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4 := by
    intro l hl
    obtain ⟨n, hnC, rfl⟩ := Finset.mem_image.mp hl
    rw [hS_filter]
    have hfeq :
        U.filter (fun u => (Φ u).2 = (Ψ n).1 * (Φ u).1 + (Ψ n).2) =
        U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) :=
      Finset.filter_congr fun u hu => hΨ_inc n hnC u hu
    rw [hfeq]
    exact (hC n hnC).2
  exact ⟨S, L, hS_card, hL_card, hS_fst_inj, hS_cap, hL4⟩
