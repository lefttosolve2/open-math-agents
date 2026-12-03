import OMAStatements.S_arxiv_2309_09918

namespace OMA.X_arxiv_2309_09918

open OMA.S_arxiv_2309_09918

def continuant : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | a :: l =>
    let c := continuant l
    (a * c.1 + c.2, c.1)

lemma continuant_pos (l : List ℤ) (h : ∀ a ∈ l, 0 < a) :
    0 < (continuant l).1 ∧ 0 ≤ (continuant l).2 := by
  induction l with
  | nil => norm_num [continuant]
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨h₁, h₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha h₁) h₂, h₁.le⟩

lemma denominator_pos (l : List ℤ) (hn : l ≠ []) (h : ∀ a ∈ l, 0 < a) :
    0 < (continuant l).2 := by
  cases l with
  | nil => contradiction
  | cons a l => exact (continuant_pos l (fun b hb => h b (List.mem_cons_of_mem a hb))).1

lemma cf_continuant (l : List ℤ) (hn : l ≠ []) (h : ∀ a ∈ l, 0 < a) :
    cf l = ((continuant l).1 : ℚ) / (continuant l).2 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp [cf, continuant]
    | cons b l =>
      let t := b :: l
      have htail : ∀ x ∈ t, 0 < x := fun x hx => h x (List.mem_cons_of_mem a hx)
      have ht : t ≠ [] := by simp [t]
      have h₁ : ((continuant t).1 : ℚ) ≠ 0 := by
        exact_mod_cast (continuant_pos t htail).1.ne'
      have h₂ : ((continuant t).2 : ℚ) ≠ 0 := by
        exact_mod_cast (denominator_pos t ht htail).ne'
      change (a : ℚ) + 1 / cf t =
        ((a * (continuant t).1 + (continuant t).2 : ℤ) : ℚ) / (continuant t).1
      rw [ih ht htail]
      change (a : ℚ) + 1 / (((continuant t).1 : ℚ) / (continuant t).2) = _
      push_cast
      field_simp [h₁, h₂]

lemma cf_signed (a b c : ℤ) (hc : c ≠ 0) (hbc : b * c + 1 ≠ 0) :
    cf [a, b, c] = ((continuant [a, b, c]).1 : ℚ) / (continuant [a, b, c]).2 := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hbc' : (b : ℚ) * c + 1 ≠ 0 := by exact_mod_cast hbc
  have hinner : (b : ℚ) + 1 / c ≠ 0 := by
    intro h
    field_simp at h
    exact hbc' (by simpa using h)
  simp only [cf, continuant, mul_one, add_zero]
  push_cast
  field_simp [hinner, hbc']

lemma check_expansion (w v u : ℤ) (hu : u ≠ 0) (l : List ℤ) (hn : l ≠ [])
    (hp : ∀ x ∈ l, 0 < x)
    (hcross : (continuant [2 * w, v, 2 * u]).1 * (continuant l).2 =
      (continuant l).1 * (continuant [2 * w, v, 2 * u]).2) :
    cf [2 * w, v, 2 * u] = cf l ∧ ∀ x ∈ l, 0 < x := by
  have hbc : v * (2 * u) + 1 ≠ 0 := by
    rw [show v * (2 * u) = 2 * (v * u) by ring]
    omega
  have hleft : ((continuant [2 * w, v, 2 * u]).2 : ℚ) ≠ 0 := by
    exact_mod_cast (show (continuant [2 * w, v, 2 * u]).2 ≠ 0 by
      simpa [continuant] using hbc)
  have hright : ((continuant l).2 : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos l hn hp).ne'
  refine ⟨?_, hp⟩
  rw [cf_signed _ _ _ (by omega) hbc, cf_continuant _ hn hp, div_eq_div_iff hleft hright]
  exact_mod_cast hcross

end OMA.X_arxiv_2309_09918

open OMA.X_arxiv_2309_09918

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u h
  have hw : 0 < w := by rcases h with h | h <;> omega
  have hu : u ≠ 0 := by
    intro hu
    subst u
    rcases h with h | h <;> norm_num at h
  have hsmall (h' : u = -1) : w = 1 := by
    subst u
    rcases h with h | h
    · exact h.1
    · norm_num at h
  have hwlarge (hu' : 2 ≤ u) : 2 ≤ w := by
    rcases h with h | h <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu'
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rintro rfl hneg
    apply check_expansion w 1 u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · intro hv hu'
    obtain rfl := hsmall hu'
    subst u
    apply check_expansion 1 v (-1) hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · intro hv hneg
    apply check_expansion w v u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · rintro rfl hu'
    have := hwlarge hu'
    apply check_expansion w (-1) u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · rintro rfl hu'
    apply check_expansion w (-2) u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · intro hv hu'
    apply check_expansion w v u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · rintro rfl hneg
    apply check_expansion w (-1) u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
      simp
  · intro hv hu'
    obtain rfl := hsmall hu'
    subst u
    apply check_expansion 1 v (-1) hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
  · intro hv hneg
    apply check_expansion w v u hu _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [continuant]
      ring_nf
