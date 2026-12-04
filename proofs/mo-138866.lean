import OMAStatements.S_mo_138866
import Mathlib.Tactic

namespace OMA.S_mo_138866

private lemma dist_sq_eq (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private noncomputable def bucket (d : ℝ) (u : ℂ) : Fin 3 :=
  if u.im ≤ -(d / 2) then 0
  else if u.im ≤ d / 2 then 1
  else 2

private lemma bucket_inj {d : ℝ} (hd : 0 < d) {u v : ℂ}
    (hu_re : 0 ≤ u.re) (hv_re : 0 ≤ v.re)
    (hu_norm : u.re ^ 2 + u.im ^ 2 = d ^ 2) (hv_norm : v.re ^ 2 + v.im ^ 2 = d ^ 2)
    (hu_top : u.re = 0 → 0 < u.im) (hv_top : v.re = 0 → 0 < v.im)
    (huv : d ^ 2 ≤ (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2)
    (hb : bucket d u = bucket d v) : u = v := by
  have hu_im_gt : -d < u.im := by
    have hge : -d ≤ u.im := by nlinarith
    rcases eq_or_lt_of_le hge with h | h
    · exfalso
      have hre : u.re = 0 := by nlinarith
      have hpos := hu_top hre
      linarith
    · exact h
  have hv_im_gt : -d < v.im := by
    have hge : -d ≤ v.im := by nlinarith
    rcases eq_or_lt_of_le hge with h | h
    · exfalso
      have hre : v.re = 0 := by nlinarith
      have hpos := hv_top hre
      linarith
    · exact h
  have hu_im_le : u.im ≤ d := by nlinarith
  have hv_im_le : v.im ≤ d := by nlinarith
  exfalso
  by_cases h1u : u.im ≤ -(d / 2)
  · have h1v : v.im ≤ -(d / 2) := by
      by_contra hnot
      simp only [bucket, if_pos h1u, if_neg hnot] at hb
      split_ifs at hb <;> simp at hb
    have hu_pos : 0 < u.re := lt_of_le_of_ne hu_re fun h0 => by linarith [hu_top h0.symm]
    have hv_pos : 0 < v.re := lt_of_le_of_ne hv_re fun h0 => by linarith [hv_top h0.symm]
    have him : (u.im - v.im) ^ 2 < d ^ 2 / 4 := by nlinarith
    have hre : (u.re - v.re) ^ 2 < 3 / 4 * d ^ 2 := by
      have hu2 : u.re ^ 2 ≤ 3 / 4 * d ^ 2 := by nlinarith
      have hv2 : v.re ^ 2 ≤ 3 / 4 * d ^ 2 := by nlinarith
      rcases le_total u.re v.re with hle | hle
      · nlinarith
      · nlinarith
    linarith
  · by_cases h2u : u.im ≤ d / 2
    · have h1v : ¬ v.im ≤ -(d / 2) := by
        intro h1v
        simp only [bucket, if_neg h1u, if_pos h2u, if_pos h1v] at hb
        simp at hb
      have h2v : v.im ≤ d / 2 := by
        by_contra hnot
        simp only [bucket, if_neg h1u, if_pos h2u, if_neg h1v, if_neg hnot] at hb
        simp at hb
      have hu_im_lo : -(d / 2) < u.im := not_le.mp h1u
      have hv_im_lo : -(d / 2) < v.im := not_le.mp h1v
      have hu2 : 3 / 4 * d ^ 2 ≤ u.re ^ 2 := by nlinarith only [hu_norm, hu_im_lo, h2u, hd]
      have hv2 : 3 / 4 * d ^ 2 ≤ v.re ^ 2 := by nlinarith only [hv_norm, hv_im_lo, h2v, hd]
      have hsq : (3 / 4 * d ^ 2) ^ 2 ≤ (u.re * v.re) ^ 2 := by
        have hmul := mul_le_mul hu2 hv2 (by positivity) (sq_nonneg u.re)
        nlinarith only [hmul]
      have hre_prod : 3 / 4 * d ^ 2 ≤ u.re * v.re := by
        have hnn : 0 ≤ u.re * v.re := mul_nonneg hu_re hv_re
        nlinarith only [hsq, hnn, hd]
      have him_prod : -(d ^ 2 / 4) < u.im * v.im := by
        rcases le_total 0 u.im with hu0 | hu0 <;> rcases le_total 0 v.im with hv0 | hv0 <;>
          nlinarith only [hu_im_lo, hv_im_lo, h2u, h2v, hu0, hv0, hd]
      nlinarith only [hu_norm, hv_norm, huv, hre_prod, him_prod]
    · have h1v : ¬ v.im ≤ -(d / 2) := by
        intro h1v
        simp only [bucket, if_neg h1u, if_neg h2u, if_pos h1v] at hb
        simp at hb
      have h2v : ¬ v.im ≤ d / 2 := by
        intro h2v
        simp only [bucket, if_neg h1u, if_neg h2u, if_neg h1v, if_pos h2v] at hb
        simp at hb
      have hu_lo : d / 2 < u.im := not_le.mp h2u
      have hv_lo : d / 2 < v.im := not_le.mp h2v
      have him : (u.im - v.im) ^ 2 < d ^ 2 / 4 := by
        nlinarith only [hu_lo, hv_lo, hu_im_le, hv_im_le, hd]
      have hu2 : u.re ^ 2 < 3 / 4 * d ^ 2 := by nlinarith only [hu_norm, hu_lo, hd]
      have hv2 : v.re ^ 2 < 3 / 4 * d ^ 2 := by nlinarith only [hv_norm, hv_lo, hd]
      have hre : (u.re - v.re) ^ 2 < 3 / 4 * d ^ 2 := by
        rcases le_total u.re v.re with hle | hle
        · nlinarith only [hu_re, hv_re, hv2, hle]
        · nlinarith only [hu_re, hv_re, hu2, hle]
      linarith only [huv, him, hre]

private lemma bucket_inj_fixed {d : ℝ} (hd : 0 < d) {u v : ℂ}
    (hu_re : 0 ≤ u.re) (hv_re : 0 ≤ v.re)
    (hu_norm : u.re ^ 2 + u.im ^ 2 = d ^ 2) (hv_norm : v.re ^ 2 + v.im ^ 2 = d ^ 2)
    (hu_top : u.re = 0 → 0 < u.im) (hv_top : v.re = 0 → 0 < v.im)
    (hne : u ≠ v) (huv : d ^ 2 ≤ (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2) :
    bucket d u ≠ bucket d v := fun hb =>
  hne (bucket_inj hd hu_re hv_re hu_norm hv_norm hu_top hv_top huv hb)

private lemma exists_lex_min (S : Finset ℂ) (hS : S.Nonempty) :
    ∃ x₀ ∈ S, ∀ y ∈ S, x₀.re < y.re ∨ (x₀.re = y.re ∧ x₀.im ≤ y.im) := by
  classical
  let f : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im)
  obtain ⟨x₀, hx₀S, hmin⟩ := S.exists_min_image f hS
  refine ⟨x₀, hx₀S, fun y hy => ?_⟩
  have hle : f x₀ ≤ f y := hmin y hy
  rw [Prod.Lex.le_iff] at hle
  rcases hle with hlt | ⟨hre, him⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hre, him⟩

private lemma color_aux (n : ℕ) :
    ∀ (S : Finset ℂ) (d : ℝ), S.card ≤ n → 0 < d →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) →
      ∃ c : ℂ → Fin 4, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → d < dist x y := by
  classical
  induction n with
  | zero =>
    intro S d hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact ⟨fun _ => 0, fun x hx => by simp [hS] at hx⟩
  | succ n ih =>
    intro S d hcard hd hsep
    by_cases hS : S.Nonempty
    · obtain ⟨x₀, hx₀S, hmin⟩ := exists_lex_min S hS
      let S' : Finset ℂ := S.erase x₀
      have hcard' : S'.card ≤ n := by
        have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀S
        have h2 : 1 ≤ S.card := Finset.card_pos.mpr hS
        omega
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ dist x y := fun x hx y hy hxy =>
        hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      obtain ⟨c', hc'⟩ := ih S' d hcard' hd hsep'
      let N : Finset ℂ := S'.filter fun y => dist x₀ y = d
      have hN_card : N.card ≤ 3 := by
        have hinj : Set.InjOn (fun y : ℂ => bucket d (y - x₀)) (N : Set ℂ) := by
          intro y₁ hy₁ y₂ hy₂ hb
          by_contra hne
          simp only [Finset.mem_coe, N, Finset.mem_filter, S', Finset.mem_erase] at hy₁ hy₂
          have hre₁ : 0 ≤ (y₁ - x₀).re := by
            rcases hmin y₁ hy₁.1.2 with h | ⟨h, _⟩ <;> simp [Complex.sub_re] <;> linarith
          have hre₂ : 0 ≤ (y₂ - x₀).re := by
            rcases hmin y₂ hy₂.1.2 with h | ⟨h, _⟩ <;> simp [Complex.sub_re] <;> linarith
          have htop₁ : (y₁ - x₀).re = 0 → 0 < (y₁ - x₀).im := by
            intro hre0
            rcases hmin y₁ hy₁.1.2 with h | ⟨hre, him⟩
            · simp [Complex.sub_re] at hre0; linarith
            · simp only [Complex.sub_im, sub_pos]
              refine lt_of_le_of_ne him fun heq => hy₁.1.1 (Complex.ext hre.symm heq.symm)
          have htop₂ : (y₂ - x₀).re = 0 → 0 < (y₂ - x₀).im := by
            intro hre0
            rcases hmin y₂ hy₂.1.2 with h | ⟨hre, him⟩
            · simp [Complex.sub_re] at hre0; linarith
            · simp only [Complex.sub_im, sub_pos]
              refine lt_of_le_of_ne him fun heq => hy₂.1.1 (Complex.ext hre.symm heq.symm)
          have hnorm₁ : (y₁ - x₀).re ^ 2 + (y₁ - x₀).im ^ 2 = d ^ 2 := by
            have := dist_sq_eq y₁ x₀
            rw [dist_comm, hy₁.2] at this
            simpa [Complex.sub_re, Complex.sub_im] using this.symm
          have hnorm₂ : (y₂ - x₀).re ^ 2 + (y₂ - x₀).im ^ 2 = d ^ 2 := by
            have := dist_sq_eq y₂ x₀
            rw [dist_comm, hy₂.2] at this
            simpa [Complex.sub_re, Complex.sub_im] using this.symm
          have hsep12 : d ^ 2 ≤ ((y₁ - x₀).re - (y₂ - x₀).re) ^ 2 + ((y₁ - x₀).im - (y₂ - x₀).im) ^ 2 := by
            have hd12 : d ≤ dist y₁ y₂ := hsep y₁ hy₁.1.2 y₂ hy₂.1.2 hne
            have hsq : d ^ 2 ≤ dist y₁ y₂ ^ 2 := by nlinarith
            rw [dist_sq_eq] at hsq
            simpa [Complex.sub_re, Complex.sub_im] using hsq
          have hsub_ne : y₁ - x₀ ≠ y₂ - x₀ := fun h => hne (sub_left_inj.mp h)
          exact bucket_inj_fixed hd hre₁ hre₂ hnorm₁ hnorm₂ htop₁ htop₂ hsub_ne hsep12 hb
        have hle := Finset.card_le_card_of_injOn (fun y : ℂ => bucket d (y - x₀))
          (fun _ _ => Finset.mem_univ _) hinj
        simpa using hle
      have hused : (N.image c').card < (Finset.univ : Finset (Fin 4)).card := by
        have h1 : (N.image c').card ≤ N.card := Finset.card_image_le
        have h2 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun z => if z = x₀ then col else c' z, fun x hx y hy hxy hceq => ?_⟩
      by_cases hx0 : x = x₀
      · subst hx0
        have hy0 : y ≠ x := Ne.symm hxy
        simp only [↓reduceIte, if_neg hy0] at hceq
        have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hy0, hy⟩
        have hge : d ≤ dist x y := hsep x hx y hy hxy
        refine lt_of_le_of_ne hge fun heq => hcol ?_
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS', heq.symm⟩, hceq.symm⟩
      · by_cases hy0 : y = x₀
        · subst hy0
          simp only [if_neg hx0, ↓reduceIte] at hceq
          have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hx0, hx⟩
          have hge : d ≤ dist x y := hsep x hx y hy hxy
          refine lt_of_le_of_ne hge fun heq => hcol ?_
          rw [dist_comm] at heq
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS', heq.symm⟩, hceq⟩
        · simp only [if_neg hx0, if_neg hy0] at hceq
          exact hc' x (Finset.mem_erase.mpr ⟨hx0, hx⟩) y (Finset.mem_erase.mpr ⟨hy0, hy⟩) hxy hceq
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨fun _ => 0, fun x hx => by simp [hS] at hx⟩

private lemma solution_proof :
    ∀ (S : Finset ℂ) (d : ℝ), 0 < d →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) →
      ∃ c : ℂ → Fin 4, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → d < dist x y :=
  fun S d hd hsep => color_aux S.card S d le_rfl hd hsep

end OMA.S_mo_138866

theorem OMA.solution : type_of% @OMA.S_mo_138866.main :=
  OMA.S_mo_138866.solution_proof
