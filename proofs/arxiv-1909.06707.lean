import OMAStatements.S_arxiv_1909_06707
import Mathlib

namespace OMA.X_arxiv_1909_06707

open OMA.S_arxiv_1909_06707

private noncomputable def c : ℝ := 1 / Real.sqrt 2

private theorem csq : c ^ 2 = 1 / 2 := by
  rw [c,div_pow,one_pow,Real.sq_sqrt (by norm_num)]

private theorem first_zero (t a b : ℝ) :
    t ^ 4 / 2 + a ^ 4 + b ^ 4 - 2 * a * b * t ^ 2 = 0 ↔
      (a = t * c ∧ b = t * c) ∨ (a = -(t * c) ∧ b = -(t * c)) := by
  have hfac : t ^ 4 / 2 + a ^ 4 + b ^ 4 - 2 * a * b * t ^ 2 =
      (a ^ 2 - b ^ 2) ^ 2 + 2 * (a * b - t ^ 2 / 2) ^ 2 := by ring
  rw [hfac,add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity),mul_eq_zero]
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro ⟨hs, hp⟩
    have hd : a ^ 2 = b ^ 2 := by nlinarith [sq_eq_zero_iff.mp hs]
    have hab : a * b = t ^ 2 / 2 := by linarith [sq_eq_zero_iff.mp hp]
    have heq : a = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
      · exact h
      · rw [h] at hab
        have hb : b = 0 := by
          have hsq : b ^ 2 = 0 := by nlinarith [sq_nonneg t,sq_nonneg b]
          exact sq_eq_zero_iff.mp hsq
        simp [h,hb]
    have ha : a ^ 2 = (t * c) ^ 2 := by
      rw [mul_pow,csq]
      rw [← heq] at hab
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hh | hh
    · exact Or.inl ⟨hh,heq.symm.trans hh⟩
    · exact Or.inr ⟨hh,heq.symm.trans hh⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    all_goals
      constructor
      · ring
      · apply sq_eq_zero_iff.mpr
        have hc : (t*c)^2 = t^2/2 := by rw [mul_pow,csq]; ring
        nlinarith only [hc]

private theorem second_zero (t a b : ℝ) :
    t ^ 6 / 3 + a ^ 6 / 6 + a ^ 2 * b ^ 4 / 2 - a ^ 2 * b ^ 2 * t ^ 2 = 0 ↔
      (t = 0 ∧ a = 0) ∨ (a ^ 2 = t ^ 2 ∧ b ^ 2 = t ^ 2) := by
  have hfac : t ^ 6 / 3 + a ^ 6 / 6 + a ^ 2 * b ^ 4 / 2 - a ^ 2 * b ^ 2 * t ^ 2 =
      (a ^ 2 - t ^ 2) ^ 2 * (a ^ 2 + 2 * t ^ 2) / 6 +
        a ^ 2 * (b ^ 2 - t ^ 2) ^ 2 / 2 := by ring
  rw [hfac,add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp only [div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro ⟨ha,hb⟩
    have hA : a ^ 2 = t ^ 2 := by
      rcases ha with h | h
      · linarith
      · nlinarith [sq_nonneg a,sq_nonneg t]
    rcases hb with h | h
    · left
      have ht : t ^ 2 = 0 := by simpa [h] using hA.symm
      exact ⟨sq_eq_zero_iff.mp ht,h⟩
    · exact Or.inr ⟨hA,sub_eq_zero.mp h⟩
  · rintro (⟨rfl,rfl⟩ | ⟨ha,hb⟩)
    · simp
    · simp [ha,hb]

private theorem third_zero_pos (t A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    t ^ 6 + A ^ 4 * B ^ 2 + A ^ 2 * B ^ 4 - 3 * A ^ 2 * B ^ 2 * t ^ 2 = 0 ↔
      (t = 0 ∧ A * B = 0) ∨ (A ^ 2 = t ^ 2 ∧ B ^ 2 = t ^ 2) := by
  have hfac : t ^ 6 + A ^ 4 * B ^ 2 + A ^ 2 * B ^ 4 - 3 * A ^ 2 * B ^ 2 * t ^ 2 =
      (A * B) ^ 2 * (A - B) ^ 2 + (A * B - t ^ 2) ^ 2 * (2 * (A * B) + t ^ 2) := by
    ring
  rw [hfac,add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp only [mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro ⟨hAB,hT⟩
    have hp : A * B = t ^ 2 := by
      rcases hT with h | h
      · linarith
      · nlinarith [mul_nonneg hA hB,sq_nonneg t]
    rcases hAB with h | h
    · have ht : t ^ 2 = 0 := hp.symm.trans (mul_eq_zero.mpr h)
      exact Or.inl ⟨sq_eq_zero_iff.mp ht,h⟩
    · have hh : A = B := sub_eq_zero.mp h
      exact Or.inr ⟨by rw [← hh,pow_two] at hp; simpa only [pow_two] using hp,
        by rw [hh,pow_two] at hp; simpa only [pow_two] using hp⟩
  · rintro (⟨rfl,h⟩ | ⟨hAs,hBs⟩)
    · simp [h]
    · have hh : A = B := by
        have hab := sq_eq_sq_iff_eq_or_eq_neg.mp (hAs.trans hBs.symm)
        rcases hab with h | h
        · exact h
        · linarith
      have hp : A * B = t ^ 2 := by rw [← hh,← pow_two,hAs]
      exact ⟨Or.inr (sub_eq_zero.mpr hh),Or.inl (sub_eq_zero.mpr hp)⟩

private theorem third_zero (t a b : ℝ) :
    t ^ 6 + a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 - 3 * a ^ 2 * b ^ 2 * t ^ 2 = 0 ↔
      (t = 0 ∧ a * b = 0) ∨ (a ^ 2 = t ^ 2 ∧ b ^ 2 = t ^ 2) := by
  have hab := third_zero_pos t |a| |b| (abs_nonneg _) (abs_nonneg _)
  have ha4 : |a| ^ 4 = a ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  have hb4 : |b| ^ 4 = b ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simpa only [ha4,hb4,sq_abs,← abs_mul,abs_eq_zero] using hab

private theorem coords2 (x : Fin 2 → ℝ) (a b : ℝ) :
    x = ![a,b] ↔ x 0 = a ∧ x 1 = b := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    funext i
    fin_cases i
    · exact ha
    · exact hb

private theorem coords3 (x : Fin 3 → ℝ) (s a b d : ℝ) :
    x = s • ![a,b,d] ↔ x 0 = s*a ∧ x 1 = s*b ∧ x 2 = s*d := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨ha,hb,hd⟩
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd

private theorem not_all_zero {x : Fin 3 → ℝ} (h : x ≠ 0) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    x 2 ≠ 0 := by
  intro h2
  apply h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem cone_nonzero {x : Fin 3 → ℝ} {s a b d : ℝ} (hs : s ≠ 0)
    (hp : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) (hx : x = s • ![a,b,d]) : x ≠ 0 := by
  rintro rfl
  obtain ⟨h0,h1,h2⟩ := (coords3 _ _ _ _ _).mp hx
  change 0 = s*a at h0
  change 0 = s*b at h1
  change 0 = s*d at h2
  rcases hp with h | h | h
  · exact mul_ne_zero hs h h0.symm
  · exact mul_ne_zero hs h h1.symm
  · exact mul_ne_zero hs h h2.symm

private theorem f1_set :
    {x | f1 x = 0} = {![c,c], ![-c,-c]} := by
  ext x
  have hf : f1 x = 1 ^ 4 / 2 + x 0 ^ 4 + x 1 ^ 4 - 2*x 0*x 1*1 ^ 2 := by
    unfold f1
    ring
  change f1 x = 0 ↔ _
  rw [hf,first_zero]
  simp [coords2]

private theorem g1_set :
    {x | x ≠ 0 ∧ g1 x = 0} = cone {![1,c,c], ![1,-c,-c]} := by
  ext x
  have hg : g1 x = (x 0)^4/2 + (x 1)^4 + (x 2)^4 - 2*x 1*x 2*(x 0)^2 := by
    unfold g1
    ring
  change (x ≠ 0 ∧ g1 x = 0) ↔ _
  rw [hg,first_zero]
  constructor
  · rintro ⟨hn,hxy⟩
    have ht : x 0 ≠ 0 := by
      intro h0
      rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        have h1' : x 1 = 0 := by simpa [h0] using h1
      all_goals exact not_all_zero hn h0 h1' (by simpa [h0] using h2)
    rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨x 0,ht,![1,c,c],by simp,(coords3 _ _ _ _ _).2 ⟨by simp,h1,h2⟩⟩
    · exact ⟨x 0,ht,![1,-c,-c],by simp,
        (coords3 _ _ _ _ _).2 ⟨by simp,by simpa using h1,by simpa using h2⟩⟩
  · rintro ⟨s,hs,p,hp,hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · have ⟨h0,h1,h2⟩ := (coords3 _ _ _ _ _).mp hx
      exact ⟨cone_nonzero hs (by simp) hx,Or.inl ⟨by simpa [h0] using h1,by simpa [h0] using h2⟩⟩
    · have ⟨h0,h1,h2⟩ := (coords3 _ _ _ _ _).mp hx
      exact ⟨cone_nonzero hs (by simp) hx,Or.inr ⟨by simpa [h0] using h1,by simpa [h0] using h2⟩⟩

private theorem affine_four (F : (Fin 2 → ℝ) → ℝ)
    (hF : ∀ x, F x = 0 ↔ x 0 ^ 2 = 1 ∧ x 1 ^ 2 = 1) :
    {x | F x = 0} = {![1,1], ![1,-1], ![-1,1], ![-1,-1]} := by
  ext x
  change F x = 0 ↔ _
  rw [hF]
  have hs (z : ℝ) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
    simpa using (sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := (1 : ℝ)))
  simp only [hs]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,coords2]
  tauto

private theorem f2_set :
    {x | f2 x = 0} = {![1,1], ![1,-1], ![-1,1], ![-1,-1]} := by
  apply affine_four
  intro x
  have h := second_zero 1 (x 0) (x 1)
  have hf : f2 x = 1 ^ 6 / 3 + (x 0)^6/6 + (x 0)^2*(x 1)^4/2 -
      (x 0)^2*(x 1)^2*1^2 := by
    unfold f2
    ring
  rw [hf]
  simpa using h

private theorem f3_set :
    {x | f3 x = 0} = {![1,1], ![1,-1], ![-1,1], ![-1,-1]} := by
  apply affine_four
  intro x
  simpa [f3] using third_zero 1 (x 0) (x 1)

private theorem cone_four (x : Fin 3 → ℝ) :
    (x ≠ 0 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2) ↔
      x ∈ cone {![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]} := by
  constructor
  · rintro ⟨hn,h1,h2⟩
    have ht : x 0 ≠ 0 := by
      intro hz
      have hz1 : x 1 = 0 := sq_eq_zero_iff.mp (by simpa [hz] using h1)
      have hz2 : x 2 = 0 := sq_eq_zero_iff.mp (by simpa [hz] using h2)
      exact not_all_zero hn hz hz1 hz2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1 | h1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2 | h2
    · exact ⟨x 0,ht,![1,1,1],by simp,(coords3 _ _ _ _ _).2 (by simp [h1,h2])⟩
    · exact ⟨x 0,ht,![1,1,-1],by simp,(coords3 _ _ _ _ _).2 (by simp [h1,h2])⟩
    · exact ⟨x 0,ht,![1,-1,1],by simp,(coords3 _ _ _ _ _).2 (by simp [h1,h2])⟩
    · exact ⟨x 0,ht,![1,-1,-1],by simp,(coords3 _ _ _ _ _).2 (by simp [h1,h2])⟩
  · rintro ⟨s,hs,p,hp,hx⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      obtain ⟨h0,h1,h2⟩ := (coords3 _ _ _ _ _).mp hx <;>
      exact ⟨cone_nonzero hs (by simp) hx, by simp [h0,h1], by simp [h0,h2]⟩

private theorem cone_axis2 (x : Fin 3 → ℝ) :
    (x ≠ 0 ∧ x 0 = 0 ∧ x 1 = 0) ↔ x ∈ cone {![0,0,1]} := by
  constructor
  · rintro ⟨hn,h0,h1⟩
    exact ⟨x 2,not_all_zero hn h0 h1,![0,0,1],by simp,(coords3 _ _ _ _ _).2 (by simp [h0,h1])⟩
  · rintro ⟨s,hs,p,hp,hx⟩
    obtain rfl := Set.mem_singleton_iff.mp hp
    obtain ⟨h0,h1,_⟩ := (coords3 _ _ _ _ _).mp hx
    exact ⟨cone_nonzero hs (by norm_num) hx,by simpa using h0,by simpa using h1⟩

private theorem cone_axis1 (x : Fin 3 → ℝ) :
    (x ≠ 0 ∧ x 0 = 0 ∧ x 2 = 0) ↔ x ∈ cone {![0,1,0]} := by
  constructor
  · rintro ⟨hn,h0,h2⟩
    have h1 : x 1 ≠ 0 := fun h => not_all_zero hn h0 h h2
    exact ⟨x 1,h1,![0,1,0],by simp,(coords3 _ _ _ _ _).2 (by simp [h0,h2])⟩
  · rintro ⟨s,hs,p,hp,hx⟩
    obtain rfl := Set.mem_singleton_iff.mp hp
    obtain ⟨h0,_,h2⟩ := (coords3 _ _ _ _ _).mp hx
    exact ⟨cone_nonzero hs (by norm_num) hx,by simpa using h0,by simpa using h2⟩

private theorem cone_union (P Q : Set (Fin 3 → ℝ)) :
    cone (P ∪ Q) = cone P ∪ cone Q := by
  ext x
  change (∃ t : ℝ, t ≠ 0 ∧ ∃ p ∈ P ∪ Q, x = t • p) ↔
    (∃ t : ℝ, t ≠ 0 ∧ ∃ p ∈ P, x = t • p) ∨
    (∃ t : ℝ, t ≠ 0 ∧ ∃ p ∈ Q, x = t • p)
  constructor
  · rintro ⟨t,ht,p,hp,hx⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨t,ht,p,hp,hx⟩
    · exact Or.inr ⟨t,ht,p,hp,hx⟩
  · rintro (⟨t,ht,p,hp,hx⟩ | ⟨t,ht,p,hp,hx⟩)
    · exact ⟨t,ht,p,Or.inl hp,hx⟩
    · exact ⟨t,ht,p,Or.inr hp,hx⟩

private theorem g2_set :
    {x | x ≠ 0 ∧ g2 x = 0} =
      cone {![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![0,0,1]} := by
  have hP : ({![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![0,0,1]} :
      Set (Fin 3 → ℝ)) = {![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]} ∪ {![0,0,1]} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union]
    tauto
  rw [hP,cone_union]
  ext x
  have hg : g2 x = (x 0)^6/3 + (x 1)^6/6 + (x 1)^2*(x 2)^4/2 -
      (x 1)^2*(x 2)^2*(x 0)^2 := by
    unfold g2
    ring
  change (x ≠ 0 ∧ g2 x = 0) ↔ _ ∨ _
  rw [hg,second_zero,← cone_four,← cone_axis2]
  tauto

private theorem g3_set :
    {x | x ≠ 0 ∧ g3 x = 0} =
      cone {![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![0,1,0], ![0,0,1]} := by
  have hP : ({![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1], ![0,1,0], ![0,0,1]} :
      Set (Fin 3 → ℝ)) =
      {![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]} ∪ ({![0,1,0]} ∪ {![0,0,1]}) := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union]
    tauto
  rw [hP,cone_union,cone_union]
  ext x
  change (x ≠ 0 ∧ g3 x = 0) ↔ _ ∨ _ ∨ _
  rw [g3,third_zero,mul_eq_zero,← cone_four,← cone_axis1,← cone_axis2]
  tauto

end OMA.X_arxiv_1909_06707

open OMA.X_arxiv_1909_06707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707.main := by
  exact ⟨⟨f1_set,g1_set⟩,⟨f2_set,g2_set⟩,⟨f3_set,g3_set⟩⟩
