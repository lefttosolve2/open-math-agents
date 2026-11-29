import OMAStatements.S_arxiv_2608_10616
import Mathlib

namespace OMA.S_arxiv_2608_10616.Proof

open OMA.S_arxiv_2608_10616

/-- The valuation on `Option α` attached to `v : α → ℚ`. -/
def valOf {α : Type} (v : α → ℚ) : Option α → WithTop ℚ
  | none => ⊤
  | some x => ((v x : ℚ) : WithTop ℚ)

/-- The smallest valued mosaic on `Option α` with trivial negation. -/
def mos (α : Type) (v : α → ℚ) : ValuedMosaic ℚ where
  carrier := Option α
  zero := none
  neg := id
  addRel a b c := (a = none ∧ c = b) ∨ (b = none ∧ c = a) ∨ (a = b ∧ c = none)
  invol := fun _ => rfl
  zero_add := by
    intro a c
    constructor
    · rintro (⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · rw [h1, h2]
      · rw [← h1, h2]
    · intro h
      exact Or.inl ⟨rfl, h⟩
  comm := by
    intro a b c
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  rev := by
    intro a b c
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inl ⟨h2, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inl ⟨h2, h1⟩
  val := valOf v
  atTop := by
    intro a
    cases a with
    | none => simp [valOf]
    | some x => simp [valOf]
  val_neg := fun _ => rfl
  bound := by
    rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; subst h2; simp [valOf]
    · subst h1; subst h2; simp [valOf]
    · subst h2; simp [valOf]
  unequal := by
    rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) hne
    · subst h1; subst h2; simp [valOf]
    · subst h1; subst h2; simp [valOf]
    · subst h1; exact absurd rfl hne

/-- The lax homomorphism induced by a valuation-increasing map. -/
def hom {α β : Type} (v : α → ℚ) (w : β → ℚ) (φ : α → β) (hφ : ∀ x, v x ≤ w (φ x)) :
    LaxHom (mos α v) (mos β w) where
  map := Option.map φ
  unit := rfl
  respects := by
    rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; subst h2; exact Or.inl ⟨rfl, rfl⟩
    · subst h1; subst h2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · subst h1; subst h2; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  increasing := by
    intro a
    cases a with
    | none => exact le_rfl
    | some x => exact WithTop.coe_le_coe.2 (hφ x)

/-- No rational number separates the positive rationals of square below `2` from those of
square above `2`. -/
lemma no_cut (w : ℚ) (hlow : ∀ v : ℚ, 0 < v → v ^ 2 < 2 → v ≤ w)
    (hup : ∀ r : ℚ, 0 < r → 2 < r ^ 2 → w ≤ r) : False := by
  have hw1 : 1 ≤ w := hlow 1 (by norm_num) (by norm_num)
  have hd : 0 < w + 2 := by linarith
  set c : ℚ := (2 * w + 2) / (w + 2) with hc
  have hcd : c * (w + 2) = 2 * w + 2 := by rw [hc]; field_simp
  have hcpos : 0 < c := by rw [hc]; positivity
  have hsq : c ^ 2 * (w + 2) ^ 2 = (2 * w + 2) ^ 2 := by rw [← hcd]; ring
  rcases lt_trichotomy (w ^ 2) 2 with h | h | h
  · have h1 : w < c := by
      apply lt_of_mul_lt_mul_right _ hd.le
      rw [hcd]; nlinarith
    have h2 : c ^ 2 < 2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg (w + 2))
      rw [hsq]; nlinarith
    exact absurd (hlow c hcpos h2) (not_le.2 h1)
  · have hR : ((w : ℝ)) ^ 2 = 2 := by exact_mod_cast h
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := by
      have : (0 : ℚ) ≤ w := by linarith
      exact_mod_cast this
    have : Real.sqrt 2 = (w : ℝ) := by
      rw [← hR]; exact Real.sqrt_sq hw0
    exact irrational_sqrt_two.ne_rat w this
  · have h1 : c < w := by
      apply lt_of_mul_lt_mul_right _ hd.le
      rw [hcd]; nlinarith
    have h2 : 2 < c ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg (w + 2))
      rw [hsq]; nlinarith
    exact absurd (hup c hcpos h2) (not_le.2 h1)

end OMA.S_arxiv_2608_10616.Proof

open OMA.S_arxiv_2608_10616 OMA.S_arxiv_2608_10616.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_10616.main) := by
  intro h
  have H : HasLaxCoequalizers ℚ := h ℚ
  let V : Type := {v : ℚ // 0 < v ∧ v ^ 2 < 2}
  let f : LaxHom (mos (V × V) (fun p => min p.1.1 p.2.1)) (mos V (fun v => v.1)) :=
    hom _ _ Prod.fst (fun p => min_le_left _ _)
  let g : LaxHom (mos (V × V) (fun p => min p.1.1 p.2.1)) (mos V (fun v => v.1)) :=
    hom _ _ Prod.snd (fun p => min_le_right _ _)
  obtain ⟨Q, q, hq, huniv⟩ := H _ _ f g
  let v0 : V := ⟨1, by norm_num, by norm_num⟩
  have hx : ∀ v : V, q.map (some v) = q.map (some v0) := fun v => hq (some (v, v0))
  have hlow : ∀ v : V, ((v.1 : ℚ) : WithTop ℚ) ≤ Q.val (q.map (some v0)) := by
    intro v
    rw [← hx v]
    exact q.increasing (some v)
  have hup : ∀ r : ℚ, 0 < r → 2 < r ^ 2 →
      Q.val (q.map (some v0)) ≤ ((r : ℚ) : WithTop ℚ) := by
    intro r hr hr2
    have hVr : ∀ v : V, v.1 ≤ r := fun v =>
      le_of_lt (lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith [v.2.2]))
    let hh : LaxHom (mos V (fun v => v.1)) (mos Unit (fun _ => r)) :=
      hom _ _ (fun _ => ()) hVr
    obtain ⟨u, hu, -⟩ := huniv _ hh (by intro a; cases a <;> rfl)
    have hinc := u.increasing (q.map (some v0))
    rw [hu (some v0)] at hinc
    exact hinc
  have hne : Q.val (q.map (some v0)) ≠ ⊤ := by
    intro htop
    have := hup 2 (by norm_num) (by norm_num)
    rw [htop] at this
    exact WithTop.coe_ne_top (top_le_iff.1 this)
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 hne
  refine no_cut w (fun v hv hv2 => ?_) (fun r hr hr2 => ?_)
  · have := hlow ⟨v, hv, hv2⟩
    rw [← hw] at this
    exact WithTop.coe_le_coe.1 this
  · have := hup r hr hr2
    rw [← hw] at this
    exact WithTop.coe_le_coe.1 this
