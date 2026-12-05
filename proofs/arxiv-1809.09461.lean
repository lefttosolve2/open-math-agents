import OMAStatements.S_arxiv_1809_09461

namespace OMA.S_arxiv_1809_09461

lemma rhs_rewrite (b d : ℤ) :
    (∃ a c : ℤ, (c = 0 ∨ c = -1 ∨ c = -2) ∧
      ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c) ↔
    ∃ a : ℤ, b = 2 * a ∧
      (d + a - a ^ 2 = 0 ∨ d + a - a ^ 2 = -1 ∨ d + a - a ^ 2 = -2) := by
  constructor
  · rintro ⟨a, c, hc, h⟩
    have h0 := h 0
    have h1 := h 1
    simp [quadratic] at h0 h1
    have habq : (b : ℚ) = 2 * (a : ℚ) := by linarith
    have hab : b = 2 * a := by exact_mod_cast habq
    have hacq : (c : ℚ) = (d + a - a ^ 2 : ℤ) := by
      rw [habq] at h0
      norm_num at h0
      calc
        (c : ℚ) = (a : ℚ) - (a : ℚ) ^ 2 + (d : ℚ) := by linarith [h0]
        _ = (d + a - a ^ 2 : ℤ) := by push_cast; ring
    have hac : c = d + a - a ^ 2 := by exact_mod_cast hacq
    rcases hc with hcz | hcz | hcz
    · exact ⟨a, hab, Or.inl (hac.symm.trans hcz)⟩
    · exact ⟨a, hab, Or.inr (Or.inl (hac.symm.trans hcz))⟩
    · exact ⟨a, hab, Or.inr (Or.inr (hac.symm.trans hcz))⟩
  · rintro ⟨a, hab, hc⟩
    refine ⟨a, d + a - a ^ 2, ?_, ?_⟩
    · rcases hc with hcz | hcz | hcz
      · exact Or.inl hcz
      · exact Or.inr (Or.inl hcz)
      · exact Or.inr (Or.inr hcz)
    · intro x
      rcases hc with h0 | h1 | h2
      · rw [hab]
        norm_num [quadratic]
        ring
      · rw [hab]
        norm_num [quadratic]
        ring
      · rw [hab]
        norm_num [quadratic]
        ring

end OMA.S_arxiv_1809_09461

namespace OMA.S_arxiv_1809_09461

lemma norm_step (b d : ℤ) (x : ℚ) (hx : 1 < padicNorm 2 x) :
    padicNorm 2 (quadratic b d x) = padicNorm 2 x ^ 2 := by
  have hp : 0 < padicNorm 2 x := by linarith
  have hs : padicNorm 2 x < padicNorm 2 x ^ 2 := by nlinarith [mul_pos hp (sub_pos.mpr hx)]
  have hb := mul_le_mul_of_nonneg_right (padicNorm.of_int (p := 2) b) hp.le
  have hl : padicNorm 2 ((b : ℚ) * x) < padicNorm 2 x ^ 2 := by rw [padicNorm.mul]; linarith
  have hd : padicNorm 2 (d : ℚ) < padicNorm 2 x ^ 2 := lt_of_le_of_lt (padicNorm.of_int d) (hx.trans hs)
  have hsq : padicNorm 2 (x ^ 2) = padicNorm 2 x ^ 2 := by simp only [pow_two, padicNorm.mul]
  have hsum : padicNorm 2 (x ^ 2 + b * x) = padicNorm 2 x ^ 2 := by
    rw [padicNorm.add_eq_max_of_ne (by rw [hsq]; exact hl.ne'), hsq, max_eq_left hl.le]
  unfold quadratic
  rw [padicNorm.add_eq_max_of_ne (by rw [hsum]; exact hd.ne'), hsum, max_eq_left hd.le]

lemma even_of_finite (b d : ℤ) (hf : (Set.range (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite) :
    ∃ a : ℤ, b = 2*a := by
  by_contra hn
  have ho : b = 2 * (b / 2) + 1 := by
    by_contra h
    exact hn ⟨b / 2, by omega⟩
  have he : -(b : ℚ) / 2 = (-(b / 2 : ℤ) : ℤ) + (-1 / 2 : ℚ) := by
    have h : (b : ℚ) = 2 * ((b / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast ho
    push_cast
    linarith
  have htwo : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := padicNorm.padicNorm_p (p := 2) (by decide)
  have hh : padicNorm 2 (-1 / 2 : ℚ) = 2 := by rw [padicNorm.div, htwo]; norm_num [padicNorm.neg, padicNorm.one]
  let u := fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2)
  have hbase : 1 < padicNorm 2 (u 0) := by
    change 1 < padicNorm 2 (-(b : ℚ) / 2)
    rw [he]
    have hh' : padicNorm 2 ((-(b / 2) : ℤ) : ℚ) < padicNorm 2 (-1 / 2 : ℚ) := by rw [hh]; linarith [padicNorm.of_int (p := 2) (-(b / 2))]
    rw [padicNorm.add_eq_max_of_ne hh'.ne, max_eq_right hh'.le, hh]; norm_num
  have hrec (n : ℕ) : u (n+1) = quadratic b d (u n) := Function.iterate_succ_apply' ..
  have hgt (n : ℕ) : 1 < padicNorm 2 (u n) := by
    induction n with
    | zero => exact hbase
    | succ n ih => rw [hrec, norm_step b d _ ih]; nlinarith [sq_nonneg (padicNorm 2 (u n) - 1)]
  have hm : StrictMono (fun n => padicNorm 2 (u n)) := strictMono_nat_of_lt_succ fun n => by
    rw [hrec, norm_step b d _ (hgt n)]; nlinarith [sq_nonneg (padicNorm 2 (u n) - 1), hgt n]
  exact Set.infinite_range_of_injective (f := u) (fun i j hij => hm.injective (congrArg (padicNorm 2) hij)) hf

end OMA.S_arxiv_1809_09461

namespace OMA.S_arxiv_1809_09461

def centeredSeq (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => centeredSeq c n ^ 2 + c

lemma centered_escape (c : ℤ) (h : ¬(c = 0 ∨ c = -1 ∨ c = -2)) :
    StrictMono (fun n : ℕ => centeredSeq c (n+2)) := by
  have h0 : c ≤ -3 ∨ 1 ≤ c := by omega
  have hbase : 2 ≤ centeredSeq c 2 ∧ 1 ≤ centeredSeq c 2 + c := by
    norm_num [centeredSeq]
    rcases h0 with hn | hp
    · constructor <;> nlinarith [mul_nonneg (show 0 ≤ -c-3 by omega) (show 0 ≤ -c by omega)]
    · constructor <;> nlinarith [mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ c+1 by omega)]
  have step (x : ℤ) (hx : 2 ≤ x) (hy : 1 ≤ x+c) : x < x^2+c := by
    nlinarith [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x by omega)]
  have hinv (n : ℕ) : 2 ≤ centeredSeq c (n+2) ∧ 1 ≤ centeredSeq c (n+2) + c := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      change 2 ≤ centeredSeq c (n+2)^2+c ∧ 1 ≤ centeredSeq c (n+2)^2+c+c
      have := step _ ih.1 ih.2
      omega
  exact strictMono_nat_of_lt_succ fun n => step _ (hinv n).1 (hinv n).2

lemma centered_good (c : ℤ) (hc : c = 0 ∨ c = -1 ∨ c = -2) : (Set.range (centeredSeq c)).Finite := by
  have inv (n : ℕ) : centeredSeq c n = 0 ∨ centeredSeq c n = c ∨ (c = -2 ∧ centeredSeq c n = 2) := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      change _ ^ 2 + c = 0 ∨ _ ^ 2 + c = c ∨ (c = -2 ∧ _ ^ 2 + c = 2)
      rcases ih with hz | hz | ⟨rfl,hz⟩
      · simp [hz]
      · rw [hz]; rcases hc with rfl | rfl | rfl <;> norm_num
      · rw [hz]; norm_num
  apply (Set.toFinite ({0, c, 2} : Set ℤ)).subset
  rintro _ ⟨n,rfl⟩
  rcases inv n with h | h | ⟨_,h⟩ <;> simp [h]

end OMA.S_arxiv_1809_09461

namespace OMA.S_arxiv_1809_09461

lemma centered_class (c : ℤ) : (Set.range (centeredSeq c)).Finite ↔ c = 0 ∨ c = -1 ∨ c = -2 := by
  refine ⟨?_, centered_good c⟩
  intro hf
  by_contra hn
  exact Set.infinite_range_of_injective (centered_escape c hn).injective (hf.subset (Set.range_comp_subset_range (fun n : ℕ => n + 2) (centeredSeq c)))

lemma translated_iter (a d : ℤ) (n : ℕ) : ((quadratic (2*a) d)^[n]) (-((2*a : ℤ) : ℚ) / 2) = (centeredSeq (d+a-a^2) n : ℚ) - a := by
  induction n with
  | zero => simp [centeredSeq]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [quadratic, centeredSeq, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring

lemma translated_class (a d : ℤ) : (Set.range (fun n : ℕ => ((quadratic (2*a) d)^[n]) (-((2*a : ℤ) : ℚ) / 2))).Finite ↔
    d+a-a^2 = 0 ∨ d+a-a^2 = -1 ∨ d+a-a^2 = -2 := by
  simp only [translated_iter]
  let g : ℤ → ℚ := fun z => (z : ℚ) - (a : ℚ)
  change (Set.range (g ∘ centeredSeq (d+a-a^2))).Finite ↔ _
  rw [Set.range_comp, Set.finite_image_iff, centered_class]
  intro x _ y _ h
  exact_mod_cast (sub_left_inj.mp h : (x : ℚ) = (y : ℚ))

end OMA.S_arxiv_1809_09461

open OMA.S_arxiv_1809_09461

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := by
  intro b d
  rw [rhs_rewrite]
  constructor
  · intro hf
    obtain ⟨a, rfl⟩ := even_of_finite b d hf
    exact ⟨a, rfl, (translated_class a d).mp hf⟩
  · rintro ⟨a, rfl, hc⟩
    exact (translated_class a d).mpr hc
