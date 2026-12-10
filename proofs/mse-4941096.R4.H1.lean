import OMAReductions.R_mse_4941096_R4

/-!
# Impossibility of width-3 equal-first-and-second-outdegree integer digraphs

Proves `OMA.R_mse_4941096_R4.H1`: no `exampleGraph` on `ℤ` has uniform arc length at most `3`.

1. Using `OMA.R_mse_4941096_R4.all_degrees_ge_three` (`3 ≤ (out v).card` for all `v`) and a
   telescoping potential counting backward arcs crossing each cut, we show `(out v).card = 3`
   for all sufficiently large `v ≥ R`.
2. Locally on any interval `[v - 3, v + 3]` of outdegree-3 vertices, if `v - 1 ∉ out v` then
   `out v` cannot contain a directed 3-cycle, so it has a sink `s ∈ out v` with
   `second out v = out s`; bounding the neighborhood of an extreme vertex of `out v` forces
   `out v = {v + 1, v + 2, v + 3}` (and by negation symmetry, `v + 1 ∉ out v` forces
   `out v = {v - 3, v - 2, v - 1}`).
3. Either some `v ≥ R + 3` has `v + 1 ∈ out v`, forcing three consecutive forward-saturated
   vertices and blocking backward cut crossings, or none does, forcing three consecutive
   backward-saturated vertices and blocking forward cut crossings; both contradict
   `OMA.R_mse_4941096_R4.crosses_cut`.
-/

namespace MSE4941096R4H1

open OMA.S_mse_4941096 OMA.R_mse_4941096_R4

private def ind (out : ℤ → Finset ℤ) (u w : ℤ) : ℕ :=
  if w ∈ out u then 1 else 0

private def phi (out : ℤ → Finset ℤ) (v : ℤ) : ℕ :=
  ind out v (v - 1) + ind out v (v - 2) + ind out v (v - 3) +
  ind out (v + 1) (v - 1) + ind out (v + 1) (v - 2) +
  ind out (v + 2) (v - 1)

private lemma out_card_eq_six (out : ℤ → Finset ℤ)
    (hloop : ∀ v, v ∉ out v)
    (hw : ∀ v w, w ∈ out v → v - 3 ≤ w ∧ w ≤ v + 3) (v : ℤ) :
    (out v).card =
      ind out v (v + 1) + ind out v (v + 2) + ind out v (v + 3) +
      ind out v (v - 1) + ind out v (v - 2) + ind out v (v - 3) := by
  let U : Finset ℤ := {v + 1, v + 2, v + 3, v - 1, v - 2, v - 3}
  have hsub : out v ⊆ U := by
    intro w hw'
    have h1 := hw v w hw'
    have h2 : w ≠ v := fun h => hloop v (h ▸ hw')
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hfilt : U.filter (· ∈ out v) = out v := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [← hfilt, Finset.card_filter]
  have h1 : v + 1 ∉ ({v + 2, v + 3, v - 1, v - 2, v - 3} : Finset ℤ) := by simp; omega
  have h2 : v + 2 ∉ ({v + 3, v - 1, v - 2, v - 3} : Finset ℤ) := by simp; omega
  have h3 : v + 3 ∉ ({v - 1, v - 2, v - 3} : Finset ℤ) := by simp; omega
  have h4 : v - 1 ∉ ({v - 2, v - 3} : Finset ℤ) := by simp
  have h5 : v - 2 ∉ ({v - 3} : Finset ℤ) := by simp
  simp only [U]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  simp only [ind]
  omega

private lemma ind_pair_le_one (out : ℤ → Finset ℤ)
    (h2 : ∀ v w, w ∈ out v → v ∉ out w) (u w : ℤ) :
    ind out u w + ind out w u ≤ 1 := by
  unfold ind
  split_ifs with h1 h2'
  · exact absurd h2' (h2 u w h1)
  · omega
  · omega
  · omega

private lemma phi_step (out : ℤ → Finset ℤ)
    (hloop : ∀ v, v ∉ out v)
    (h2 : ∀ v w, w ∈ out v → v ∉ out w)
    (hw : ∀ v w, w ∈ out v → v - 3 ≤ w ∧ w ≤ v + 3) (v : ℤ) :
    phi out (v + 1) + (out v).card ≤ phi out v + 3 := by
  have hc := out_card_eq_six out hloop hw v
  have p1 := ind_pair_le_one out h2 v (v + 1)
  have p2 := ind_pair_le_one out h2 v (v + 2)
  have p3 := ind_pair_le_one out h2 v (v + 3)
  have hphi : phi out (v + 1) =
      ind out (v + 1) v + ind out (v + 1) (v - 1) + ind out (v + 1) (v - 2) +
      ind out (v + 2) v + ind out (v + 2) (v - 1) +
      ind out (v + 3) v := by
    unfold phi
    simp only [show v + 1 - 1 = v by omega, show v + 1 - 2 = v - 1 by omega,
               show v + 1 - 3 = v - 2 by omega, show v + 1 + 1 = v + 2 by omega,
               show v + 1 + 2 = v + 3 by omega]
  unfold phi at *
  omega

private lemma exists_ray_card_three (out : ℤ → Finset ℤ) (hg : exampleGraph out)
    (hw : ∀ v w, w ∈ out v → v - 3 ≤ w ∧ w ≤ v + 3) :
    ∃ R : ℤ, ∀ v : ℤ, R ≤ v → (out v).card = 3 := by
  classical
  have hdeg : ∀ v, 3 ≤ (out v).card := all_degrees_ge_three hg
  have hstep : ∀ v, phi out (v + 1) + (out v).card ≤ phi out v + 3 :=
    phi_step out hg.1 hg.2.1 hw
  have hdec : ∀ k : ℕ, phi out ((k + 1 : ℕ) : ℤ) ≤ phi out (k : ℤ) := by
    intro k
    have hs := hstep (k : ℤ)
    have hd := hdeg (k : ℤ)
    rw [Nat.cast_add, Nat.cast_one]
    omega
  have hex : ∃ m : ℕ, ∃ k : ℕ, phi out (k : ℤ) = m := ⟨phi out 0, 0, rfl⟩
  obtain ⟨R, hR⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, phi out (R : ℤ) ≤ phi out (k : ℤ) := by
    intro k
    rw [hR]
    exact Nat.find_min' hex ⟨k, rfl⟩
  have hconst : ∀ d : ℕ, phi out ((R + d : ℕ) : ℤ) = phi out (R : ℤ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : phi out ((R + d + 1 : ℕ) : ℤ) ≤ phi out ((R + d : ℕ) : ℤ) := hdec (R + d)
      have h2 : phi out (R : ℤ) ≤ phi out ((R + (d + 1) : ℕ) : ℤ) := hmin (R + (d + 1))
      have h3 : R + (d + 1) = R + d + 1 := by omega
      rw [h3] at h2 ⊢
      omega
  refine ⟨(R : ℤ), fun v hv => ?_⟩
  set d : ℕ := (v - (R : ℤ)).toNat
  have hvd : v = ((R + d : ℕ) : ℤ) := by dsimp [d]; omega
  have hvd1 : v + 1 = ((R + (d + 1) : ℕ) : ℤ) := by dsimp [d]; omega
  have hs := hstep v
  have hd := hdeg v
  have hc1 := hconst d
  have hc2 := hconst (d + 1)
  rw [← hvd] at hc1
  rw [← hvd1] at hc2
  omega

private lemma card_pair_le_two (a b : ℤ) : ({a, b} : Finset ℤ).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private lemma card_triple_le_three (a b c : ℤ) : ({a, b, c} : Finset ℤ).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_pair_le_two b c))

private lemma no_minus_one_forces_pos (out : ℤ → Finset ℤ)
    (hloop : ∀ v, v ∉ out v)
    (h2 : ∀ v w, w ∈ out v → v ∉ out w)
    (hw : ∀ v w, w ∈ out v → v - 3 ≤ w ∧ w ≤ v + 3)
    (htight : ∀ v, (out v).card = (second out v).card)
    (v : ℤ) (hcard : ∀ x, v - 3 ≤ x → x ≤ v + 3 → (out x).card = 3)
    (hm1 : v - 1 ∉ out v) :
    out v = {v + 1, v + 2, v + 3} := by
  classical
  have hv3 : (out v).card = 3 := hcard v (by omega) (by omega)
  have hne_v : (out v).Nonempty := Finset.card_pos.mp (by omega)
  by_contra hne
  have hex_left : ∃ a ∈ out v, a ≤ v - 2 := by
    by_contra hno
    push Not at hno
    have hsub : out v ⊆ {v + 1, v + 2, v + 3} := by
      intro x hx
      have h1 := hw v x hx
      have h2' := hno x hx
      have h3 : x ≠ v := fun h => hloop v (h ▸ hx)
      have h4 : x ≠ v - 1 := fun h => hm1 (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hv3]; exact card_triple_le_three _ _ _))
  have hex_right : ∃ b ∈ out v, v + 1 ≤ b := by
    by_contra hno
    push Not at hno
    have hsub : out v ⊆ {v - 3, v - 2} := by
      intro x hx
      have h1 := hw v x hx
      have h2' := hno x hx
      have h3 : x ≠ v := fun h => hloop v (h ▸ hx)
      have h4 : x ≠ v - 1 := fun h => hm1 (h ▸ hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := (Finset.card_le_card hsub).trans (card_pair_le_two _ _)
    omega
  have hsink : ∃ s ∈ out v, ∀ u ∈ out v, u ∉ out s := by
    by_contra hno
    push Not at hno
    obtain ⟨w1, hw1⟩ := hne_v
    obtain ⟨w2, hw2v, hw2⟩ := hno w1 hw1
    obtain ⟨w3, hw3v, hw3⟩ := hno w2 hw2v
    have n12 : w1 ≠ w2 := fun h => hloop w1 (h ▸ hw2)
    have n23 : w2 ≠ w3 := fun h => hloop w2 (h ▸ hw3)
    have n13 : w1 ≠ w3 := fun h => h2 w1 w2 hw2 (by rw [h]; exact hw3)
    have hsub3 : ({w1, w2, w3} : Finset ℤ) ⊆ out v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({w1, w2, w3} : Finset ℤ).card = 3 := by
      simp [n12, n13, n23]
    have heq3 : out v = {w1, w2, w3} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    obtain ⟨w4, hw4v, hw4⟩ := hno w3 hw3v
    have hw41 : w4 = w1 := by
      rw [heq3] at hw4v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw4v
      rcases hw4v with h | h | h
      · exact h
      · exact absurd (h ▸ hw4) (h2 w2 w3 hw3)
      · exact absurd (h ▸ hw4) (hloop w3)
    rw [hw41] at hw4
    have hdist : ∀ x ∈ out v, ∀ y ∈ out v, y ≤ x + 3 := by
      intro x hx y hy
      rw [heq3] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have d12 := hw w1 w2 hw2
      have d23 := hw w2 w3 hw3
      have d31 := hw w3 w1 hw4
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
    obtain ⟨a, ha, ha_le⟩ := hex_left
    obtain ⟨b, hb, hb_ge⟩ := hex_right
    have ha_ge := (hw v a ha).1
    by_cases ha3 : a = v - 3
    · have := hdist a ha b hb
      omega
    · have ha2 : a = v - 2 := by omega
      have hdiff_ne : ∃ c ∈ out v, c ≠ a ∧ c ≠ b := by
        by_contra hno'
        push Not at hno'
        have hsub : out v ⊆ {a, b} := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hca : c = a
          · exact Or.inl hca
          · exact Or.inr (hno' c hc hca)
        have := (Finset.card_le_card hsub).trans (card_pair_le_two a b)
        omega
      obtain ⟨c, hcv, hca, hcb⟩ := hdiff_ne
      have hcw := hw v c hcv
      have hcne_v : c ≠ v := fun h => hloop v (h ▸ hcv)
      have hcne_m1 : c ≠ v - 1 := fun h => hm1 (h ▸ hcv)
      have dab := hdist a ha b hb
      have dac := hdist a ha c hcv
      have dcb := hdist c hcv b hb
      omega
  obtain ⟨s, hsv, hs⟩ := hsink
  have hsw := hw v s hsv
  have hsec_eq : out s = second out v := by
    have hsub : out s ⊆ second out v := by
      intro y hy
      simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨⟨s, hsv, hy⟩, fun hyv => hs y hyv hy⟩
    apply Finset.eq_of_subset_of_card_le hsub
    rw [← htight v, hv3, hcard s hsw.1 hsw.2]
  have hout_sub : ∀ x ∈ out v, out x ⊆ out v ∪ out s := by
    intro x hx y hy
    rw [Finset.mem_union]
    by_cases hyv : y ∈ out v
    · exact Or.inl hyv
    · refine Or.inr ?_
      rw [hsec_eq]
      simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨⟨x, hx, hy⟩, hyv⟩
  have hs_ne_v : s ≠ v := fun h => hloop v (h ▸ hsv)
  have hs_ne_m1 : s ≠ v - 1 := fun h => hm1 (h ▸ hsv)
  by_cases hs_left : s ≤ v - 2
  · let b := (out v).max' hne_v
    have hbv : b ∈ out v := Finset.max'_mem _ _
    have hbmax : ∀ x ∈ out v, x ≤ b := fun x hx => Finset.le_max' _ x hx
    obtain ⟨b0, hb0v, hb0ge⟩ := hex_right
    have hb_ge : v + 1 ≤ b := hb0ge.trans (hbmax b0 hb0v)
    have hbw := hw v b hbv
    have hb3 : (out b).card = 3 := hcard b hbw.1 hbw.2
    have hb_sub := hout_sub b hbv
    have hbnv : v ∉ out b := h2 v b hbv
    have hbnb : b ∉ out b := hloop b
    by_cases hb_eq3 : b = v + 3
    · have hsub : out b ⊆ insert (v + 1) (((out v).erase s).erase b) := by
        intro y hy
        have hyw := hw b y hy
        have hyu := hb_sub hy
        rw [Finset.mem_union] at hyu
        simp only [Finset.mem_insert, Finset.mem_erase]
        rcases hyu with hyv | hys
        · right
          refine ⟨fun hyb_eq => hbnb (hyb_eq ▸ hy), ?_, hyv⟩
          intro hys_eq
          omega
        · left
          have hysw := hw s y hys
          have hyv_ne : y ≠ v := fun h => hbnv (h ▸ hy)
          omega
      have hc1 : ((out v).erase s).card = 2 := by
        rw [Finset.card_erase_of_mem hsv, hv3]
      have hbm : b ∈ (out v).erase s := Finset.mem_erase.mpr ⟨by omega, hbv⟩
      have hc2 : (((out v).erase s).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hbm, hc1]
      have hle2 : (insert (v + 1) (((out v).erase s).erase b)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have := (Finset.card_le_card hsub).trans hle2
      omega
    · by_cases hb_eq2 : b = v + 2
      · have hsub : out b ⊆ {v - 1, v + 1} := by
          intro y hy
          have hyw := hw b y hy
          have hyu := hb_sub hy
          rw [Finset.mem_union] at hyu
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hyv_ne : y ≠ v := fun h => hbnv (h ▸ hy)
          have hyb_ne : y ≠ b := fun h => hbnb (h ▸ hy)
          rcases hyu with hyv | hys
          · have hyle := hbmax y hyv
            have hym1 : y ≠ v - 1 := fun h => hm1 (h ▸ hyv)
            omega
          · have hysw := hw s y hys
            omega
        have := (Finset.card_le_card hsub).trans (card_pair_le_two _ _)
        omega
      · have hb_eq1 : b = v + 1 := by omega
        have hsub : out b ⊆ {v - 2, v - 1} := by
          intro y hy
          have hyw := hw b y hy
          have hyu := hb_sub hy
          rw [Finset.mem_union] at hyu
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hyv_ne : y ≠ v := fun h => hbnv (h ▸ hy)
          have hyb_ne : y ≠ b := fun h => hbnb (h ▸ hy)
          rcases hyu with hyv | hys
          · have hyle := hbmax y hyv
            have hym1 : y ≠ v - 1 := fun h => hm1 (h ▸ hyv)
            omega
          · have hysw := hw s y hys
            omega
        have := (Finset.card_le_card hsub).trans (card_pair_le_two _ _)
        omega
  · have hs_ge : v + 1 ≤ s := by omega
    let a := (out v).min' hne_v
    have hav : a ∈ out v := Finset.min'_mem _ _
    have hamin : ∀ x ∈ out v, a ≤ x := fun x hx => Finset.min'_le _ x hx
    obtain ⟨a0, ha0v, ha0le⟩ := hex_left
    have ha_le : a ≤ v - 2 := (hamin a0 ha0v).trans ha0le
    have haw := hw v a hav
    have ha3 : (out a).card = 3 := hcard a haw.1 haw.2
    have ha_sub := hout_sub a hav
    have hanv : v ∉ out a := h2 v a hav
    have hana : a ∉ out a := hloop a
    by_cases ha_eq3 : a = v - 3
    · have hsub : out a ⊆ {v - 2, v - 1} := by
        intro y hy
        have hyw := hw a y hy
        have hyu := ha_sub hy
        rw [Finset.mem_union] at hyu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hyv_ne : y ≠ v := fun h => hanv (h ▸ hy)
        have hya_ne : y ≠ a := fun h => hana (h ▸ hy)
        rcases hyu with hyv | hys
        · have hyge := hamin y hyv
          have hym1 : y ≠ v - 1 := fun h => hm1 (h ▸ hyv)
          omega
        · have hysw := hw s y hys
          omega
      have := (Finset.card_le_card hsub).trans (card_pair_le_two _ _)
      omega
    · have ha_eq2 : a = v - 2 := by omega
      have hsub : out a ⊆ {v - 1, v + 1} := by
        intro y hy
        have hyw := hw a y hy
        have hyu := ha_sub hy
        rw [Finset.mem_union] at hyu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hyv_ne : y ≠ v := fun h => hanv (h ▸ hy)
        have hya_ne : y ≠ a := fun h => hana (h ▸ hy)
        rcases hyu with hyv | hys
        · have hyge := hamin y hyv
          have hym1 : y ≠ v - 1 := fun h => hm1 (h ▸ hyv)
          omega
        · have hysw := hw s y hys
          omega
      have := (Finset.card_le_card hsub).trans (card_pair_le_two _ _)
      omega

private lemma no_plus_one_forces_neg (out : ℤ → Finset ℤ)
    (hloop : ∀ v, v ∉ out v)
    (h2 : ∀ v w, w ∈ out v → v ∉ out w)
    (hw : ∀ v w, w ∈ out v → v - 3 ≤ w ∧ w ≤ v + 3)
    (htight : ∀ v, (out v).card = (second out v).card)
    (v : ℤ) (hcard : ∀ x, v - 3 ≤ x → x ≤ v + 3 → (out x).card = 3)
    (hp1 : v + 1 ∉ out v) :
    out v = {v - 3, v - 2, v - 1} := by
  classical
  let out' : ℤ → Finset ℤ := fun x => (out (-x)).image (-·)
  have hmem : ∀ x y, y ∈ out' x ↔ -y ∈ out (-x) := by
    intro x y
    simp only [out', Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro h
      exact ⟨-y, h, neg_neg y⟩
  have hcard' : ∀ x, (out' x).card = (out (-x)).card := fun x =>
    Finset.card_image_of_injective _ neg_injective
  have hloop' : ∀ x, x ∉ out' x := fun x hx => hloop (-x) ((hmem x x).mp hx)
  have h2' : ∀ x y, y ∈ out' x → x ∉ out' y := fun x y hxy hyx =>
    h2 (-x) (-y) ((hmem x y).mp hxy) ((hmem y x).mp hyx)
  have hw' : ∀ x y, y ∈ out' x → x - 3 ≤ y ∧ y ≤ x + 3 := by
    intro x y hxy
    have := hw (-x) (-y) ((hmem x y).mp hxy)
    omega
  have htight' : ∀ x, (out' x).card = (second out' x).card := by
    intro x
    have hsec : second out' x = (second out (-x)).image (-·) := by
      ext y
      simp only [second, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨z, hz, hyz⟩, hny⟩
        refine ⟨-y, ⟨⟨-z, (hmem x z).mp hz, (hmem z y).mp hyz⟩, fun h => hny ((hmem x y).mpr h)⟩,
          neg_neg y⟩
      · rintro ⟨w, ⟨⟨u, hu, hwu⟩, hnw⟩, rfl⟩
        refine ⟨⟨-u, (hmem x (-u)).mpr (by simpa using hu),
          (hmem (-u) (-w)).mpr (by simpa using hwu)⟩, ?_⟩
        intro h
        exact hnw (by simpa using (hmem x (-w)).mp h)
    rw [hcard', hsec, Finset.card_image_of_injective _ neg_injective, htight (-x)]
  have hpos := no_minus_one_forces_pos out' hloop' h2' hw' htight' (-v)
    (fun x hx1 hx2 => by rw [hcard']; exact hcard (-x) (by omega) (by omega))
    (fun h => hp1 (by
      have := (hmem (-v) (-v - 1)).mp h
      rwa [show -(-v - 1) = v + 1 by omega, neg_neg] at this))
  ext y
  have hy := congrArg (fun S : Finset ℤ => -y ∈ S) hpos
  simp only [hmem, neg_neg, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
  rw [hy]
  omega

end MSE4941096R4H1

theorem OMA.solution : OMA.R_mse_4941096_R4.H1 := by
  intro out hg hw
  obtain ⟨R, hR⟩ := MSE4941096R4H1.exists_ray_card_three out hg hw
  by_cases hpos : ∃ v : ℤ, R + 3 ≤ v ∧ v + 1 ∈ out v
  · obtain ⟨v, hv, hv1⟩ := hpos
    have h1 : out (v + 1) = {v + 2, v + 3, v + 4} := by
      have := MSE4941096R4H1.no_minus_one_forces_pos out hg.1 hg.2.1 hw hg.2.2.2.2 (v + 1)
        (fun x hx1 _ => hR x (by omega))
        (by rw [show v + 1 - 1 = v by omega]; exact hg.2.1 v (v + 1) hv1)
      simpa [show v + 1 + 1 = v + 2 by omega, show v + 1 + 2 = v + 3 by omega,
             show v + 1 + 3 = v + 4 by omega] using this
    have hv2 : v + 2 ∈ out (v + 1) := by rw [h1]; simp
    have h2 : out (v + 2) = {v + 3, v + 4, v + 5} := by
      have := MSE4941096R4H1.no_minus_one_forces_pos out hg.1 hg.2.1 hw hg.2.2.2.2 (v + 2)
        (fun x hx1 _ => hR x (by omega))
        (by rw [show v + 2 - 1 = v + 1 by omega]; exact hg.2.1 (v + 1) (v + 2) hv2)
      simpa [show v + 2 + 1 = v + 3 by omega, show v + 2 + 2 = v + 4 by omega,
             show v + 2 + 3 = v + 5 by omega] using this
    have hv3 : v + 3 ∈ out (v + 2) := by rw [h2]; simp
    have h3 : out (v + 3) = {v + 4, v + 5, v + 6} := by
      have := MSE4941096R4H1.no_minus_one_forces_pos out hg.1 hg.2.1 hw hg.2.2.2.2 (v + 3)
        (fun x hx1 _ => hR x (by omega))
        (by rw [show v + 3 - 1 = v + 2 by omega]; exact hg.2.1 (v + 2) (v + 3) hv3)
      simpa [show v + 3 + 1 = v + 4 by omega, show v + 3 + 2 = v + 5 by omega,
             show v + 3 + 3 = v + 6 by omega] using this
    obtain ⟨x, y, hx, hy, hxy⟩ := (OMA.R_mse_4941096_R4.crosses_cut out hg.2.2.1 (v + 3)).2
    have hxyw := hw x y hxy
    have hy_cases : y = v + 1 ∨ y = v + 2 ∨ y = v + 3 := by omega
    rcases hy_cases with rfl | rfl | rfl
    · have : x ∈ out (v + 1) := by rw [h1]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact hg.2.1 (v + 1) x this hxy
    · have : x ∈ out (v + 2) := by rw [h2]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact hg.2.1 (v + 2) x this hxy
    · have : x ∈ out (v + 3) := by rw [h3]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact hg.2.1 (v + 3) x this hxy
  · push Not at hpos
    have h1 : out (R + 3) = {R, R + 1, R + 2} := by
      have := MSE4941096R4H1.no_plus_one_forces_neg out hg.1 hg.2.1 hw hg.2.2.2.2 (R + 3)
        (fun x hx1 _ => hR x (by omega)) (hpos (R + 3) (by omega))
      simpa [show R + 3 - 3 = R by omega, show R + 3 - 2 = R + 1 by omega,
             show R + 3 - 1 = R + 2 by omega] using this
    have h2 : out (R + 4) = {R + 1, R + 2, R + 3} := by
      have := MSE4941096R4H1.no_plus_one_forces_neg out hg.1 hg.2.1 hw hg.2.2.2.2 (R + 4)
        (fun x hx1 _ => hR x (by omega)) (hpos (R + 4) (by omega))
      simpa [show R + 4 - 3 = R + 1 by omega, show R + 4 - 2 = R + 2 by omega,
             show R + 4 - 1 = R + 3 by omega] using this
    have h3 : out (R + 5) = {R + 2, R + 3, R + 4} := by
      have := MSE4941096R4H1.no_plus_one_forces_neg out hg.1 hg.2.1 hw hg.2.2.2.2 (R + 5)
        (fun x hx1 _ => hR x (by omega)) (hpos (R + 5) (by omega))
      simpa [show R + 5 - 3 = R + 2 by omega, show R + 5 - 2 = R + 3 by omega,
             show R + 5 - 1 = R + 4 by omega] using this
    obtain ⟨x, y, hx, hy, hxy⟩ := (OMA.R_mse_4941096_R4.crosses_cut out hg.2.2.1 (R + 5)).1
    have hxyw := hw x y hxy
    have hx_cases : x = R + 3 ∨ x = R + 4 ∨ x = R + 5 := by omega
    rcases hx_cases with rfl | rfl | rfl
    · rw [h1] at hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hxy; omega
    · rw [h2] at hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hxy; omega
    · rw [h3] at hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hxy; omega
