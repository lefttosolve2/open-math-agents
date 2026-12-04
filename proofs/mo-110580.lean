import OMAStatements.S_mo_110580
open OMA.S_mo_110580
open Set Filter

namespace MO110580

def Rel (x y : ℝ) : Prop :=
  x = y ∨ (x ≤ 0 ∧ (y = 1 ∨ y = 2)) ∨ (x < 0 ∧ y = -1)

lemma rel_refl (x : ℝ) : Rel x x := Or.inl rfl

lemma rel_trans {x y z : ℝ} (hxy : Rel x y) (hyz : Rel y z) : Rel x z := by
  rcases hxy with h | ⟨hx, h | h⟩ | ⟨hx, h⟩
  · simpa only [h] using hyz
  · subst y
    rcases hyz with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl ⟨hx, Or.inl h.symm⟩)
    · norm_num at h
    · norm_num at h
  · subst y
    rcases hyz with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl ⟨hx, Or.inr h.symm⟩)
    · norm_num at h
    · norm_num at h
  · subst y
    rcases hyz with h | ⟨_, hz⟩ | ⟨_, hz⟩
    · exact Or.inr (Or.inr ⟨hx, h.symm⟩)
    · exact Or.inr (Or.inl ⟨hx.le, hz⟩)
    · exact Or.inr (Or.inr ⟨hx, hz⟩)

lemma rel_gdelta : IsGδ {q : ℝ × ℝ | Rel q.1 q.2} := by
  have hd : IsClosed {q : ℝ × ℝ | q.1 = q.2} :=
    isClosed_eq continuous_fst continuous_snd
  have hs : IsClosed {q : ℝ × ℝ | q.1 ≤ 0} :=
    isClosed_le continuous_fst continuous_const
  have h₁ : IsClosed {q : ℝ × ℝ | q.2 = 1} :=
    isClosed_eq continuous_snd continuous_const
  have h₂ : IsClosed {q : ℝ × ℝ | q.2 = 2} :=
    isClosed_eq continuous_snd continuous_const
  have hp : IsClosed {q : ℝ × ℝ | q.2 = -1} :=
    isClosed_eq continuous_snd continuous_const
  have ho : IsOpen {q : ℝ × ℝ | q.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  exact hd.isGδ.union ((hs.inter (h₁.union h₂)).isGδ.union
    (ho.isGδ.inter hp.isGδ))

lemma common {x : ℝ} (h₁ : Rel x 1) (h₂ : Rel x 2) : x ≤ 0 := by
  rcases h₁ with h | ⟨h, _⟩ | ⟨h, _⟩
  · subst x
    rcases h₂ with h | ⟨h, _⟩ | ⟨h, _⟩ <;> norm_num at h
  · exact h
  · exact h.le

def coneOf (x : ℝ) (hx : x ≤ 0) : Cones Rel 1 2 :=
  ⟨(⟨(x, 1), Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)⟩,
    ⟨(x, 2), Or.inr (Or.inl ⟨hx, Or.inr rfl⟩)⟩), rfl, rfl, rfl⟩

def coneMap (x : ℝ) : Cones Rel 1 2 := coneOf (-|x|) (neg_nonpos.mpr (abs_nonneg x))

lemma coneMap_cont : Continuous coneMap := by
  unfold coneMap coneOf
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_abs.neg.prodMk continuous_const
  · apply Continuous.subtype_mk
    exact continuous_abs.neg.prodMk continuous_const

lemma coneMap_surj : Function.Surjective coneMap := by
  rintro ⟨⟨⟨⟨x, a⟩, ha⟩, ⟨⟨y, b⟩, hb⟩⟩, hxy, hxa, hyb⟩
  change x = y at hxy
  change a = 1 at hxa
  change b = 2 at hyb
  subst y
  subst a
  subst b
  refine ⟨x, ?_⟩
  simp [coneMap, coneOf, abs_of_nonpos (common ha hb)]

lemma cone_residual : ∀ᶠ q : Cones Rel 1 2 in residual (Cones Rel 1 2),
    Rel q.val.1.val.1 (-1) := by
  have h : IsOpen {q : Cones Rel 1 2 | q.val.1.val.1 < 0} :=
    isOpen_lt (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))) continuous_const
  have hd : Dense {q : Cones Rel 1 2 | q.val.1.val.1 < 0} := by
    intro q
    obtain ⟨x, rfl⟩ := coneMap_surj q
    apply mem_closure_iff.2
    intro o ho hx
    obtain ⟨y, hy, hn⟩ := mem_closure_iff.1 (dense_compl_singleton (0 : ℝ) x)
      (coneMap ⁻¹' o) (ho.preimage coneMap_cont) hx
    refine ⟨coneMap y, hy, ?_⟩
    change -|y| < 0
    exact neg_neg_of_pos (abs_pos.mpr (by simpa using hn))
  have hm : {q : Cones Rel 1 2 | q.val.1.val.1 < 0} ∈ residual (Cones Rel 1 2) :=
    residual_of_dense_open h hd
  filter_upwards [hm] with q hq
  exact Or.inr (Or.inr ⟨hq, rfl⟩)

lemma no_terminal : ¬ ∃ t, Rel t 1 ∧ Rel t 2 ∧ ∀ x, Rel x 1 → Rel x 2 → Rel x t := by
  rintro ⟨t, h₁, h₂, ht⟩
  have h := common h₁ h₂
  have h0 := ht 0 (Or.inr (Or.inl ⟨le_rfl, Or.inl rfl⟩))
    (Or.inr (Or.inl ⟨le_rfl, Or.inr rfl⟩))
  have hz : t = 0 := by
    rcases h0 with e | ⟨_, e | e⟩ | ⟨e, _⟩
    · exact e.symm
    · rw [e] at h
      norm_num at h
    · rw [e] at h
      norm_num at h
    · norm_num at e
  subst t
  have hn : (-1 : ℝ) ≤ 0 := by norm_num
  have hf := ht (-1) (Or.inr (Or.inl ⟨hn, Or.inl rfl⟩))
    (Or.inr (Or.inl ⟨hn, Or.inr rfl⟩))
  rcases hf with e | ⟨_, e | e⟩ | ⟨_, e⟩ <;> norm_num at e

end MO110580

theorem OMA.solution : type_of% @OMA.S_mo_110580.main := by
  refine ⟨MO110580.Rel, MO110580.rel_refl, @MO110580.rel_trans, MO110580.rel_gdelta,
    ?_, ?_, 1, 2, -1, ?_, ?_, MO110580.cone_residual, MO110580.no_terminal⟩
  · apply Continuous.subtype_mk
    exact (continuous_id.prodMk continuous_id)
  · apply Continuous.subtype_mk
    exact (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
  · exact Or.inr (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨by norm_num, Or.inr rfl⟩)
