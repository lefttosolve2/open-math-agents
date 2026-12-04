import OMAStatements.S_arxiv_2306_03200

namespace OMA.X_arxiv_2306_03200
open OMA.S_arxiv_2306_03200

lemma inE8_iff (v : Fin 8 → ℤ) : InE8 v ↔
    ((∀ i, v i % 2 = 0) ∨ (∀ i, v i % 2 = 1)) ∧ (∑ i, v i) % 4 = 0 := by
  unfold InE8
  simp only [Int.even_iff, Int.odd_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Int.emod_eq_zero_of_dvd h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Int.dvd_of_emod_eq_zero h2⟩

lemma sum_update (g : Fin 8 → ℤ → ℤ) (u : Fin 8 → ℤ) (j : Fin 8) (c : ℤ) :
    ∑ i, g i (Function.update u j c i) = ∑ i, g i (u i) - g j (u j) + g j c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Function.update_self]
  have : ∑ x ∈ Finset.univ.erase j, g x (Function.update u j c x) =
      ∑ x ∈ Finset.univ.erase j, g x (u x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring

/-- Sufficient condition for `u` to be a vector of `E₈` in the class of `v`. -/
lemma shift_ok (v u : Fin 8 → ℤ) (hv : InE8 v)
    (hp : (∀ i, (u i - v i) % 4 = 0) ∨ (∀ i, (u i - v i) % 4 = 2))
    (h8 : (∑ i, (u i - v i)) % 8 = 0) : InE8 u ∧ In2E8 (u - v) := by
  rw [inE8_iff] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have h2 : ∀ i, (u i - v i) % 2 = 0 := by
    intro i; rcases hp with h | h <;> have := h i <;> omega
  let w : Fin 8 → ℤ := fun i => (u i - v i) / 2
  have hw : ∀ i, u i - v i = 2 * w i := fun i => by have := h2 i; simp only [w]; omega
  have hsum : ∑ i, (u i - v i) = 2 * ∑ i, w i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hw i)
  have hsumu : ∑ i, u i = ∑ i, v i + ∑ i, (u i - v i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨?_, ⟨w, ?_, fun i => by simp only [Pi.sub_apply]; exact hw i⟩⟩
  · rw [inE8_iff]
    refine ⟨?_, by omega⟩
    rcases hv1 with h | h
    · left; intro i; have := h i; have := h2 i; omega
    · right; intro i; have := h i; have := h2 i; omega
  · rw [inE8_iff]
    refine ⟨?_, by omega⟩
    rcases hp with h | h
    · left; intro i; have := h i; have := hw i; omega
    · right; intro i; have := h i; have := hw i; omega


lemma res_cases (x : ℤ) (m : ℤ) (hm : 0 < m) : 0 ≤ x % m ∧ x % m < m :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩

lemma coord_even (x : ℤ) (h : x % 2 = 0) : (x ^ 2 - 2 * x) % 8 = 0 := by
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  obtain ⟨h2, h3⟩ := res_cases x 8 (by norm_num)
  generalize hr : x % 8 = r at *
  interval_cases r <;> simp at h1 <;> omega

lemma coord_odd (x : ℤ) (h : x % 2 = 1) : (x ^ 2 - 1) % 8 = 0 := by
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  obtain ⟨h2, h3⟩ := res_cases x 8 (by norm_num)
  generalize hr : x % 8 = r at *
  interval_cases r <;> simp at h1 <;> omega

lemma coord_dot (x y : ℤ) (hx : x % 2 = 0 ∨ x % 2 = 1) (hy : y % 2 = 0 ∨ y % 2 = 1) :
    (x % 2 = 0 → y % 2 = 0 → (x * y) % 4 = 0) ∧
    (x % 2 = 0 → y % 2 = 1 → (x * y - x) % 4 = 0) ∧
    (x % 2 = 1 → y % 2 = 0 → (x * y - y) % 4 = 0) ∧
    (x % 2 = 1 → y % 2 = 1 → (x * y - x - y + 1) % 4 = 0) := by
  have h1 : (x * y) % 4 = ((x % 4) * (y % 4)) % 4 := Int.mul_emod _ _ _
  obtain ⟨h2, h3⟩ := res_cases x 4 (by norm_num)
  obtain ⟨h4, h5⟩ := res_cases y 4 (by norm_num)
  generalize hr : x % 4 = r at *
  generalize hs : y % 4 = s at *
  interval_cases r <;> interval_cases s <;> simp at h1 <;> omega

lemma sq_sum (v : Fin 8 → ℤ) (hv : InE8 v) : (∑ i, v i ^ 2) % 8 = 0 := by
  rw [inE8_iff] at hv
  obtain ⟨hp, hs⟩ := hv
  rcases hp with h | h
  · have e : ∑ i, v i ^ 2 = ∑ i, (v i ^ 2 - 2 * v i) + 2 * ∑ i, v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have d : (8 : ℤ) ∣ ∑ i, (v i ^ 2 - 2 * v i) :=
      Finset.dvd_sum (fun i _ => Int.dvd_of_emod_eq_zero (coord_even _ (h i)))
    omega
  · have e : ∑ i, v i ^ 2 = ∑ i, (v i ^ 2 - 1) + 8 := by
      have : ∑ i : Fin 8, (v i ^ 2 - 1) = ∑ i, v i ^ 2 - 8 := by
        rw [Finset.sum_sub_distrib]; simp
      omega
    have d : (8 : ℤ) ∣ ∑ i, (v i ^ 2 - 1) :=
      Finset.dvd_sum (fun i _ => Int.dvd_of_emod_eq_zero (coord_odd _ (h i)))
    omega

lemma dot_sum (v w : Fin 8 → ℤ) (hv : InE8 v) (hw : InE8 w) : (∑ i, v i * w i) % 4 = 0 := by
  rw [inE8_iff] at hv hw
  obtain ⟨hp, hs⟩ := hv
  obtain ⟨hq, ht⟩ := hw
  have par : ∀ x : ℤ, x % 2 = 0 ∨ x % 2 = 1 := fun x => by omega
  rcases hp with h | h <;> rcases hq with g | g
  · have d : (4 : ℤ) ∣ ∑ i, v i * w i := Finset.dvd_sum (fun i _ =>
      Int.dvd_of_emod_eq_zero ((coord_dot _ _ (par _) (par _)).1 (h i) (g i)))
    omega
  · have d : (4 : ℤ) ∣ ∑ i, (v i * w i - v i) := Finset.dvd_sum (fun i _ =>
      Int.dvd_of_emod_eq_zero ((coord_dot _ _ (par _) (par _)).2.1 (h i) (g i)))
    rw [Finset.sum_sub_distrib] at d
    omega
  · have d : (4 : ℤ) ∣ ∑ i, (v i * w i - w i) := Finset.dvd_sum (fun i _ =>
      Int.dvd_of_emod_eq_zero ((coord_dot _ _ (par _) (par _)).2.2.1 (h i) (g i)))
    rw [Finset.sum_sub_distrib] at d
    omega
  · have d : (4 : ℤ) ∣ ∑ i, (v i * w i - v i - w i + 1) := Finset.dvd_sum (fun i _ =>
      Int.dvd_of_emod_eq_zero ((coord_dot _ _ (par _) (par _)).2.2.2 (h i) (g i)))
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at d
    simp at d
    omega

lemma norm_inv (v w u : Fin 8 → ℤ) (hv : InE8 v) (hw : InE8 w) (hu : ∀ i, u i = v i + 2 * w i) :
    e8norm u % 4 = e8norm v % 4 := by
  have e : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 + 4 * ∑ i, v i * w i + 4 * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hu i]; ring)
  have h1 := sq_sum v hv
  have h2 := dot_sum v w hv hw
  have h3 := sq_sum w hw
  unfold e8norm
  rw [e]
  omega

lemma norm_even (v : Fin 8 → ℤ) (hv : InE8 v) : e8norm v % 2 = 0 := by
  have := sq_sum v hv
  unfold e8norm
  omega


lemma neg_in2 (v : Fin 8 → ℤ) (h : In2E8 (-v)) : In2E8 v := by
  obtain ⟨w, hw, hz⟩ := h
  refine ⟨-w, ?_, fun i => by have := hz i; simp at this ⊢; linarith⟩
  rw [inE8_iff] at hw ⊢
  obtain ⟨hp, hs⟩ := hw
  refine ⟨?_, by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega⟩
  rcases hp with h | h
  · left; intro i; have := h i; simp only [Pi.neg_apply]; omega
  · right; intro i; have := h i; simp only [Pi.neg_apply]; omega

lemma type_sum (v b : Fin 8 → ℤ) (r : ℤ) (h : ∀ i, (b i - v i) % 4 = r) (hr : r = 0 ∨ r = 2) :
    (∑ i, (b i - v i)) % 4 = 0 := by
  rw [Fin.sum_univ_eight]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  omega

lemma type_update (v b : Fin 8 → ℤ) (r : ℤ) (h : ∀ i, (b i - v i) % 4 = r) (j : Fin 8) (c : ℤ)
    (hc : (c - b j) % 4 = 0) : ∀ i, (Function.update b j c i - v i) % 4 = r := by
  intro i
  by_cases hij : i = j
  · subst hij; rw [Function.update_self]; have := h i; omega
  · rw [Function.update_of_ne hij]; exact h i

lemma finish (v b : Fin 8 → ℤ) (hv : InE8 v) (hnot : ¬ In2E8 v) (hb : ∀ i, b i = 0 ∨ b i = 2)
    (r : ℤ) (hr : r = 0 ∨ r = 2) (htype : ∀ i, (b i - v i) % 4 = r) (hT : ∑ i, b i ≤ 8) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (e8norm u = 2 ∨ e8norm u = 4) := by
  have hpt : ∀ x : Fin 8 → ℤ, ∀ r : ℤ, r = 0 ∨ r = 2 → (∀ i, (x i - v i) % 4 = r) →
      (∀ i, (x i - v i) % 4 = 0) ∨ (∀ i, (x i - v i) % 4 = 2) := by
    rintro x r (rfl | rfl) h
    · exact Or.inl h
    · exact Or.inr h
  have hsq : ∀ i, b i ^ 2 = 2 * b i := fun i => by rcases hb i with h | h <;> rw [h] <;> norm_num
  have hS : ∑ i, b i ^ 2 = 2 * ∑ i, b i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hsq i)
  have hnn : ∀ i, 0 ≤ b i := fun i => by rcases hb i with h | h <;> omega
  have hD4 := type_sum v b r htype hr
  by_cases hD : (∑ i, (b i - v i)) % 8 = 0
  · obtain ⟨hbE, hb2⟩ := shift_ok v b hv (hpt b r hr htype) hD
    have hT4 : (∑ i, b i) % 4 = 0 := ((inE8_iff b).1 hbE).2
    by_cases hz : ∑ i, b i = 0
    · exfalso
      have hb0 : ∀ i, b i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hz i (Finset.mem_univ i)
      apply hnot
      apply neg_in2
      have : b - v = -v := by funext i; simp [hb0 i]
      rw [← this]; exact hb2
    · have hpos : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hnn i)
      refine ⟨b, hbE, hb2, ?_⟩
      unfold e8norm; rw [hS]; omega
  · have hD' : (∑ i, (b i - v i)) % 8 = 4 := by omega
    by_cases hz : ∑ i, b i = 0
    · have hb0 : ∀ i, b i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hz i (Finset.mem_univ i)
      let u := Function.update b 0 4
      have ht := type_update v b r htype 0 4 (by rw [hb0 0]; norm_num)
      have hsum := sum_update (fun i x => x - v i) b 0 4
      obtain ⟨huE, hu2⟩ := shift_ok v u hv (hpt u r hr ht) (by
        simp only [u]; rw [hsum, hb0 0]; omega)
      refine ⟨u, huE, hu2, Or.inr ?_⟩
      unfold e8norm
      have hsq' := sum_update (fun _ x => x ^ 2) b 0 4
      simp only [u]; rw [hsq', hS, hz, hb0 0]; norm_num
    · obtain ⟨j, hj⟩ : ∃ j, b j = 2 := by
        by_contra hne
        push Not at hne
        apply hz
        exact Finset.sum_eq_zero (fun i _ => by rcases hb i with h | h; exact h; exact absurd h (hne i))
      let u := Function.update b j (-2)
      have ht := type_update v b r htype j (-2) (by rw [hj]; norm_num)
      have hsum := sum_update (fun i x => x - v i) b j (-2)
      obtain ⟨huE, hu2⟩ := shift_ok v u hv (hpt u r hr ht) (by
        simp only [u]; rw [hsum, hj]; omega)
      have hT4 : (∑ i, u i) % 4 = 0 := ((inE8_iff u).1 huE).2
      have hsumu := sum_update (fun _ x => x) b j (-2)
      have hpos : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hnn i)
      refine ⟨u, huE, hu2, ?_⟩
      unfold e8norm
      have hsq' := sum_update (fun _ x => x ^ 2) b j (-2)
      simp only [u] at hT4 ⊢
      rw [hsq', hS, hj]
      rw [hsumu, hj] at hT4
      omega


lemma exists_odd (v : Fin 8 → ℤ) (hv : InE8 v) (hodd : ∀ i, v i % 2 = 1) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (e8norm u = 2 ∨ e8norm u = 4) := by
  let u : Fin 8 → ℤ := fun i => if v i % 4 = 1 then 1 else -1
  have hu4 : ∀ i, (u i - v i) % 4 = 0 := by
    intro i; have := hodd i; simp only [u]; split_ifs <;> omega
  have hpm : ∀ i, u i = 1 ∨ u i = -1 := by
    intro i; simp only [u]; split_ifs <;> simp
  have husq : ∀ i, u i ^ 2 = 1 := by
    intro i; rcases hpm i with h | h <;> rw [h] <;> norm_num
  have hS : ∑ i, u i ^ 2 = 8 := by
    rw [Finset.sum_congr rfl (fun i _ => husq i)]; simp
  have hD4 := type_sum v u 0 hu4 (Or.inl rfl)
  by_cases hD : (∑ i, (u i - v i)) % 8 = 0
  · obtain ⟨huE, hu2⟩ := shift_ok v u hv (Or.inl hu4) hD
    refine ⟨u, huE, hu2, Or.inl ?_⟩
    unfold e8norm; rw [hS]; norm_num
  · let u' := Function.update u 0 (-3 * u 0)
    have ht := type_update v u 0 hu4 0 (-3 * u 0) (by omega)
    have hsum := sum_update (fun i x => x - v i) u 0 (-3 * u 0)
    obtain ⟨huE, hu2⟩ := shift_ok v u' hv (Or.inl ht) (by
      simp only [u']; rw [hsum]; rcases hpm 0 with h | h <;> rw [h] <;> omega)
    refine ⟨u', huE, hu2, Or.inr ?_⟩
    unfold e8norm
    have hsq' := sum_update (fun _ x => x ^ 2) u 0 (-3 * u 0)
    simp only [u'] at hsq' ⊢
    rw [hsq', hS]
    rcases hpm 0 with h | h <;> rw [h] <;> norm_num

lemma exists_even (v : Fin 8 → ℤ) (hv : InE8 v) (hnot : ¬ In2E8 v) (hev : ∀ i, v i % 2 = 0) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (e8norm u = 2 ∨ e8norm u = 4) := by
  let u : Fin 8 → ℤ := fun i => if v i % 4 = 0 then 0 else 2
  have hu01 : ∀ i, u i = 0 ∨ u i = 2 := by
    intro i; simp only [u]; split_ifs <;> simp
  have hu4 : ∀ i, (u i - v i) % 4 = 0 := by
    intro i; have := hev i; simp only [u]; split_ifs <;> omega
  by_cases hT : ∑ i, u i ≤ 8
  · exact finish v u hv hnot hu01 0 (Or.inl rfl) hu4 hT
  · let b : Fin 8 → ℤ := fun i => 2 - u i
    have hb01 : ∀ i, b i = 0 ∨ b i = 2 := by
      intro i; simp only [b]; rcases hu01 i with h | h <;> rw [h] <;> simp
    have hbt : ∀ i, (b i - v i) % 4 = 2 := by
      intro i; simp only [b]; have := hu4 i; rcases hu01 i with h | h <;> rw [h] at this ⊢ <;> omega
    have hTb : ∑ i, b i ≤ 8 := by
      have : ∑ i, b i = 16 - ∑ i, u i := by
        simp only [b]; rw [Finset.sum_sub_distrib]; simp
      omega
    exact finish v b hv hnot hb01 2 (Or.inr rfl) hbt hTb

theorem main' : ∀ v : Fin 8 → ℤ, InE8 v → ¬ In2E8 v →
    ((∃ u, InE8 u ∧ In2E8 (u - v) ∧ e8norm u = 2) ∧
        ∀ u, InE8 u → In2E8 (u - v) → e8norm u % 4 = 2) ∨
      ((∃ u, InE8 u ∧ In2E8 (u - v) ∧ e8norm u = 4) ∧
        ∀ u, InE8 u → In2E8 (u - v) → e8norm u % 4 = 0) := by
  intro v hv hnot
  have hcls : ∀ u, InE8 u → In2E8 (u - v) → e8norm u % 4 = e8norm v % 4 := by
    rintro u - ⟨w, hw, hz⟩
    exact norm_inv v w u hv hw (fun i => by have := hz i; simp only [Pi.sub_apply] at this; omega)
  obtain ⟨u, huE, hu2, hn⟩ : ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (e8norm u = 2 ∨ e8norm u = 4) := by
    have hp := ((inE8_iff v).1 hv).1
    rcases hp with h | h
    · exact exists_even v hv hnot h
    · exact exists_odd v hv h
  have hcu := hcls u huE hu2
  rcases hn with h2 | h4
  · left
    refine ⟨⟨u, huE, hu2, h2⟩, fun u' hu' h' => ?_⟩
    rw [hcls u' hu' h', ← hcu, h2]; norm_num
  · right
    refine ⟨⟨u, huE, hu2, h4⟩, fun u' hu' h' => ?_⟩
    rw [hcls u' hu' h', ← hcu, h4]; norm_num

end OMA.X_arxiv_2306_03200

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  exact OMA.X_arxiv_2306_03200.main'
