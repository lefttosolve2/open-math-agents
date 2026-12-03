import OMAStatements.S_mo_325977
import Mathlib

namespace OMA.P_mo_325977

open OMA.S_mo_325977

private abbrev Vtx (t : ℕ) := Unit ⊕ Fin t ⊕ (Fin t × Fin t) ⊕ (Fin t × Fin t)

private def v0 {t : ℕ} : Vtx t := Sum.inl ()
private def vw {t : ℕ} (i : Fin t) : Vtx t := Sum.inr (Sum.inl i)
private def vy {t : ℕ} (i l : Fin t) : Vtx t := Sum.inr (Sum.inr (Sum.inl (i, l)))
private def vx {t : ℕ} (i j : Fin t) : Vtx t := Sum.inr (Sum.inr (Sum.inr (i, j)))

private def adjRel {t : ℕ} (u v : Vtx t) : Prop :=
  (∃ i l, (u = v0 ∧ v = vy i l) ∨ (u = vy i l ∧ v = v0)) ∨
  (∃ i l, (u = vy i l ∧ v = vw i) ∨ (u = vw i ∧ v = vy i l)) ∨
  (∃ i j, (u = vw i ∧ v = vx i j) ∨ (u = vx i j ∧ v = vw i))

private def graphVtx (t : ℕ) : SimpleGraph (Vtx t) where
  Adj := adjRel
  symm := ⟨by
    intro u v h
    rcases h with ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i, l, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i, l, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨i, l, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inl ⟨i, l, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, j, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨i, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp [v0, vw, vy, vx] at h1 h2 <;> subst h1 <;> cases h2⟩

private def posVtx (t : ℕ) : Vtx t → ℝ × ℝ
  | Sum.inl () => (0, 0)
  | Sum.inr (Sum.inl i) => (2, ((i.1 * (t + 1) : ℕ) : ℝ))
  | Sum.inr (Sum.inr (Sum.inl (i, l))) => (1, ((i.1 * (t + 1) + l.1 : ℕ) : ℝ))
  | Sum.inr (Sum.inr (Sum.inr (i, j))) => (3, ((i.1 * (t + 1) + j.1 : ℕ) : ℝ))

private lemma nat_pair_inj {t : ℕ} {i₁ i₂ l₁ l₂ : Fin t}
    (h : i₁.1 * (t + 1) + l₁.1 = i₂.1 * (t + 1) + l₂.1) : i₁ = i₂ ∧ l₁ = l₂ := by
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁.1 * (t + 1) + l₁.1 < (i₁.1 + 1) * (t + 1) := by nlinarith [l₁.2]
      have : (i₁.1 + 1) * (t + 1) ≤ i₂.1 * (t + 1) + l₂.1 := by nlinarith
      omega
    · have : i₂.1 * (t + 1) + l₂.1 < (i₂.1 + 1) * (t + 1) := by nlinarith [l₂.2]
      have : (i₂.1 + 1) * (t + 1) ≤ i₁.1 * (t + 1) + l₁.1 := by nlinarith
      omega
  have hl : l₁.1 = l₂.1 := by nlinarith
  exact ⟨Fin.ext hi, Fin.ext hl⟩

private lemma posVtx_injective (t : ℕ) : Function.Injective (posVtx t) := by
  intro u v h
  rcases u with ⟨⟩ | (i₁ | (⟨i₁, l₁⟩ | ⟨i₁, j₁⟩)) <;>
  rcases v with ⟨⟩ | (i₂ | (⟨i₂, l₂⟩ | ⟨i₂, j₂⟩)) <;>
  simp [posVtx] at h
  · rfl
  · exact congrArg vw (Fin.ext (h.resolve_right (by positivity)))
  · have hnat : i₁.1 * (t + 1) + l₁.1 = i₂.1 * (t + 1) + l₂.1 := by exact_mod_cast h
    obtain ⟨rfl, rfl⟩ := nat_pair_inj hnat
    rfl
  · have hnat : i₁.1 * (t + 1) + j₁.1 = i₂.1 * (t + 1) + j₂.1 := by exact_mod_cast h
    obtain ⟨rfl, rfl⟩ := nat_pair_inj hnat
    rfl

private lemma posVtx_fst_int (t : ℕ) (w : Vtx t) :
    (posVtx t w).1 = 0 ∨ (posVtx t w).1 = 1 ∨ (posVtx t w).1 = 2 ∨ (posVtx t w).1 = 3 := by
  rcases w with ⟨⟩ | (i | (⟨i, l⟩ | ⟨i, j⟩)) <;> simp [posVtx]

private lemma openSegment_fst_bounds {p q z : ℝ × ℝ} (hz : z ∈ openSegment ℝ p q)
    (hpq : p.1 < q.1) : p.1 < z.1 ∧ z.1 < q.1 := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  change p.1 < a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 < q.1
  have ha' : a = 1 - b := by linarith
  rw [ha']
  constructor <;> nlinarith

private lemma posVtx_not_in_openSegment (t : ℕ) (u v w : Vtx t)
    (h : (graphVtx t).Adj u v) : posVtx t w ∉ openSegment ℝ (posVtx t u) (posVtx t v) := by
  intro hm
  have hwf := posVtx_fst_int t w
  rcases h with ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hb := openSegment_fst_bounds hm (by change (0 : ℝ) < 1; norm_num)
    change (0 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 1 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith
  · rw [openSegment_symm] at hm
    have hb := openSegment_fst_bounds hm (by change (0 : ℝ) < 1; norm_num)
    change (0 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 1 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith
  · have hb := openSegment_fst_bounds hm (by change (1 : ℝ) < 2; norm_num)
    change (1 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 2 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith
  · rw [openSegment_symm] at hm
    have hb := openSegment_fst_bounds hm (by change (1 : ℝ) < 2; norm_num)
    change (1 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 2 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith
  · have hb := openSegment_fst_bounds hm (by change (2 : ℝ) < 3; norm_num)
    change (2 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 3 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith
  · rw [openSegment_symm] at hm
    have hb := openSegment_fst_bounds hm (by change (2 : ℝ) < 3; norm_num)
    change (2 : ℝ) < (posVtx t w).1 ∧ (posVtx t w).1 < 3 at hb
    rcases hwf with h0 | h1 | h2 | h3 <;> linarith

private lemma seg_01_disj {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) :
    Disjoint (openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), y₁))
      (openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), y₂)) := by
  rw [Set.disjoint_left]
  rintro z ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hEq⟩
  have hx : a₂ * 0 + b₂ * 1 = a₁ * 0 + b₁ * 1 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hEq
  have hy : a₂ * 0 + b₂ * y₂ = a₁ * 0 + b₁ * y₁ := by
    simpa [smul_eq_mul] using congrArg Prod.snd hEq
  have hb : b₂ = b₁ := by linarith
  rw [hb] at hy
  have hmul : b₁ * y₂ = b₁ * y₁ := by linarith
  exact hne (mul_left_cancel₀ (ne_of_gt hb₁) hmul).symm

private lemma seg_12_disj {t : ℕ} {i₁ i₂ l₁ l₂ : Fin t} (hne : (i₁, l₁) ≠ (i₂, l₂)) :
    Disjoint
      (openSegment ℝ ((1 : ℝ), ((i₁.1 * (t + 1) + l₁.1 : ℕ) : ℝ))
        ((2 : ℝ), ((i₁.1 * (t + 1) : ℕ) : ℝ)))
      (openSegment ℝ ((1 : ℝ), ((i₂.1 * (t + 1) + l₂.1 : ℕ) : ℝ))
        ((2 : ℝ), ((i₂.1 * (t + 1) : ℕ) : ℝ))) := by
  rw [Set.disjoint_left]
  rintro z ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hEq⟩
  have hx : a₂ * 1 + b₂ * 2 = a₁ * 1 + b₁ * 2 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hEq
  have hy : a₂ * ((i₂.1 * (t + 1) + l₂.1 : ℕ) : ℝ) + b₂ * ((i₂.1 * (t + 1) : ℕ) : ℝ) =
            a₁ * ((i₁.1 * (t + 1) + l₁.1 : ℕ) : ℝ) + b₁ * ((i₁.1 * (t + 1) : ℕ) : ℝ) := by
    simpa [smul_eq_mul] using congrArg Prod.snd hEq
  have hb : b₂ = b₁ := by linarith
  have ha : a₂ = a₁ := by linarith
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have h1 : (i₁.1 * (t + 1) + l₁.1 : ℕ) < i₂.1 * (t + 1) := by nlinarith [l₁.2]
    have h2 : i₁.1 * (t + 1) < i₂.1 * (t + 1) := by nlinarith
    have h1r : ((i₁.1 * (t + 1) + l₁.1 : ℕ) : ℝ) < ((i₂.1 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((i₁.1 * (t + 1) : ℕ) : ℝ) < ((i₂.1 * (t + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h3r : ((i₂.1 * (t + 1) : ℕ) : ℝ) ≤ ((i₂.1 * (t + 1) + l₂.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    nlinarith
  · have hi : i₁ = i₂ := Fin.ext heq
    subst hi
    have hl : ((i₁.1 * (t + 1) + l₂.1 : ℕ) : ℝ) = ((i₁.1 * (t + 1) + l₁.1 : ℕ) : ℝ) := by
      nlinarith
    have hln : i₁.1 * (t + 1) + l₂.1 = i₁.1 * (t + 1) + l₁.1 := by exact_mod_cast hl
    have : l₂ = l₁ := Fin.ext (by omega)
    exact hne (by simp [this])
  · have h1 : (i₂.1 * (t + 1) + l₂.1 : ℕ) < i₁.1 * (t + 1) := by nlinarith [l₂.2]
    have h2 : i₂.1 * (t + 1) < i₁.1 * (t + 1) := by nlinarith
    have h1r : ((i₂.1 * (t + 1) + l₂.1 : ℕ) : ℝ) < ((i₁.1 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((i₂.1 * (t + 1) : ℕ) : ℝ) < ((i₁.1 * (t + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h3r : ((i₁.1 * (t + 1) : ℕ) : ℝ) ≤ ((i₁.1 * (t + 1) + l₁.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    nlinarith

private lemma seg_23_disj {t : ℕ} {i₁ i₂ j₁ j₂ : Fin t} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint
      (openSegment ℝ ((2 : ℝ), ((i₁.1 * (t + 1) : ℕ) : ℝ))
        ((3 : ℝ), ((i₁.1 * (t + 1) + j₁.1 : ℕ) : ℝ)))
      (openSegment ℝ ((2 : ℝ), ((i₂.1 * (t + 1) : ℕ) : ℝ))
        ((3 : ℝ), ((i₂.1 * (t + 1) + j₂.1 : ℕ) : ℝ))) := by
  rw [Set.disjoint_left]
  rintro z ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hEq⟩
  have hx : a₂ * 2 + b₂ * 3 = a₁ * 2 + b₁ * 3 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hEq
  have hy : a₂ * ((i₂.1 * (t + 1) : ℕ) : ℝ) + b₂ * ((i₂.1 * (t + 1) + j₂.1 : ℕ) : ℝ) =
            a₁ * ((i₁.1 * (t + 1) : ℕ) : ℝ) + b₁ * ((i₁.1 * (t + 1) + j₁.1 : ℕ) : ℝ) := by
    simpa [smul_eq_mul] using congrArg Prod.snd hEq
  have hb : b₂ = b₁ := by linarith
  have ha : a₂ = a₁ := by linarith
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have h1 : (i₁.1 * (t + 1) + j₁.1 : ℕ) < i₂.1 * (t + 1) := by nlinarith [j₁.2]
    have h2 : i₁.1 * (t + 1) < i₂.1 * (t + 1) := by nlinarith
    have h1r : ((i₁.1 * (t + 1) + j₁.1 : ℕ) : ℝ) < ((i₂.1 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((i₁.1 * (t + 1) : ℕ) : ℝ) < ((i₂.1 * (t + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h3r : ((i₂.1 * (t + 1) : ℕ) : ℝ) ≤ ((i₂.1 * (t + 1) + j₂.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    nlinarith
  · have hi : i₁ = i₂ := Fin.ext heq
    subst hi
    have hj : ((i₁.1 * (t + 1) + j₂.1 : ℕ) : ℝ) = ((i₁.1 * (t + 1) + j₁.1 : ℕ) : ℝ) := by
      nlinarith
    have hjn : i₁.1 * (t + 1) + j₂.1 = i₁.1 * (t + 1) + j₁.1 := by exact_mod_cast hj
    have : j₂ = j₁ := Fin.ext (by omega)
    exact hne (by simp [this])
  · have h1 : (i₂.1 * (t + 1) + j₂.1 : ℕ) < i₁.1 * (t + 1) := by nlinarith [j₂.2]
    have h2 : i₂.1 * (t + 1) < i₁.1 * (t + 1) := by nlinarith
    have h1r : ((i₂.1 * (t + 1) + j₂.1 : ℕ) : ℝ) < ((i₁.1 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((i₂.1 * (t + 1) : ℕ) : ℝ) < ((i₁.1 * (t + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h3r : ((i₁.1 * (t + 1) : ℕ) : ℝ) ≤ ((i₁.1 * (t + 1) + j₁.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    nlinarith

private lemma seg_strip_disj {p₁ q₁ p₂ q₂ : ℝ × ℝ} (h1 : p₁.1 < q₁.1) (h2 : p₂.1 < q₂.1)
    (hsep : q₁.1 ≤ p₂.1 ∨ q₂.1 ≤ p₁.1) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hb1 := openSegment_fst_bounds hz1 h1
  have hb2 := openSegment_fst_bounds hz2 h2
  rcases hsep with h | h <;> linarith

private lemma openSegment_edge_disj (t : ℕ) (u v a b : Vtx t)
    (huv : (graphVtx t).Adj u v) (hab : (graphVtx t).Adj a b) (hne : s(u, v) ≠ s(a, b)) :
    Disjoint (openSegment ℝ (posVtx t u) (posVtx t v))
      (openSegment ℝ (posVtx t a) (posVtx t b)) := by
  have norm_edge : ∀ p q : Vtx t, (graphVtx t).Adj p q →
      (∃ i l, s(p, q) = s(v0, vy i l) ∧ openSegment ℝ (posVtx t p) (posVtx t q) =
          openSegment ℝ (posVtx t v0) (posVtx t (vy i l))) ∨
      (∃ i l, s(p, q) = s(vy i l, vw i) ∧ openSegment ℝ (posVtx t p) (posVtx t q) =
          openSegment ℝ (posVtx t (vy i l)) (posVtx t (vw i))) ∨
      (∃ i j, s(p, q) = s(vw i, vx i j) ∧ openSegment ℝ (posVtx t p) (posVtx t q) =
          openSegment ℝ (posVtx t (vw i)) (posVtx t (vx i j))) := by
    intro p q h
    rcases h with ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i, l, rfl, rfl⟩
    · exact Or.inl ⟨i, l, Sym2.eq_swap, openSegment_symm _ _ _⟩
    · exact Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, l, Sym2.eq_swap, openSegment_symm _ _ _⟩)
    · exact Or.inr (Or.inr ⟨i, j, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, Sym2.eq_swap, openSegment_symm _ _ _⟩)
  rcases norm_edge u v huv with ⟨i₁, l₁, he1, hs1⟩ | ⟨i₁, l₁, he1, hs1⟩ | ⟨i₁, j₁, he1, hs1⟩ <;>
  rcases norm_edge a b hab with ⟨i₂, l₂, he2, hs2⟩ | ⟨i₂, l₂, he2, hs2⟩ | ⟨i₂, j₂, he2, hs2⟩ <;>
  rw [hs1, hs2]
  · simp only [posVtx, v0, vy]
    apply seg_01_disj
    intro hEq
    have hnat : i₁.1 * (t + 1) + l₁.1 = i₂.1 * (t + 1) + l₂.1 := by exact_mod_cast hEq
    obtain ⟨rfl, rfl⟩ := nat_pair_inj hnat
    exact hne (he1.trans he2.symm)
  · exact seg_strip_disj (by simp [posVtx, v0, vy]) (by simp [posVtx, vy, vw])
      (Or.inl (by simp [posVtx, vy]))
  · exact seg_strip_disj (by simp [posVtx, v0, vy]) (by simp [posVtx, vw, vx]; norm_num)
      (Or.inl (by simp [posVtx, vy, vw]))
  · exact seg_strip_disj (by simp [posVtx, vy, vw]) (by simp [posVtx, v0, vy])
      (Or.inr (by simp [posVtx, vy]))
  · simp only [posVtx, vy, vw]
    apply seg_12_disj
    intro hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact hne (he1.trans he2.symm)
  · exact seg_strip_disj (by simp [posVtx, vy, vw]) (by simp [posVtx, vw, vx]; norm_num)
      (Or.inl (by simp [posVtx, vw]))
  · exact seg_strip_disj (by simp [posVtx, vw, vx]; norm_num) (by simp [posVtx, v0, vy])
      (Or.inr (by simp [posVtx, vy, vw]))
  · exact seg_strip_disj (by simp [posVtx, vw, vx]; norm_num) (by simp [posVtx, vy, vw])
      (Or.inr (by simp [posVtx, vw]))
  · simp only [posVtx, vw, vx]
    apply seg_23_disj
    intro hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact hne (he1.trans he2.symm)

private abbrev PathParam (t : ℕ) := Fin t × Fin t × Fin t × Fin t × Fin t

private def allPaths (t : ℕ) : Finset (PathParam t) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2.1)

private def pathVtx {t : ℕ} (p : PathParam t) : Fin 6 → Vtx t
  | ⟨0, _⟩ => vx p.1 p.2.2.1
  | ⟨1, _⟩ => vw p.1
  | ⟨2, _⟩ => vy p.1 p.2.2.2.1
  | ⟨3, _⟩ => v0
  | ⟨4, _⟩ => vy p.2.1 p.2.2.2.2
  | ⟨5, _⟩ => vw p.2.1

private lemma pathVtx_injective {t : ℕ} {p : PathParam t} (h : p.1 ≠ p.2.1) :
    Function.Injective (pathVtx p) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp [pathVtx, vx, vw, vy, v0] at hab ⊢
  · exact h hab
  · exact h hab.1
  · exact h hab.1.symm
  · exact h hab.symm

private lemma pathVtx_adj {t : ℕ} (p : PathParam t) (i : ℕ) (hi : i + 1 < 6) :
    (graphVtx t).Adj (pathVtx p ⟨i, Nat.lt_of_succ_lt hi⟩) (pathVtx p ⟨i + 1, hi⟩) := by
  have hi' : i < 5 := by omega
  interval_cases i
  · exact Or.inr (Or.inr ⟨p.1, p.2.2.1, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨p.1, p.2.2.2.1, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inl ⟨p.1, p.2.2.2.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨p.2.1, p.2.2.2.2, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨p.2.1, p.2.2.2.2, Or.inl ⟨rfl, rfl⟩⟩)

private lemma mem_pathVtx_image_iff {t : ℕ} (p : PathParam t) (u : Vtx t) :
    u ∈ Finset.univ.image (pathVtx p) ↔
      u = vx p.1 p.2.2.1 ∨ u = vw p.1 ∨ u = vy p.1 p.2.2.2.1 ∨
      u = v0 ∨ u = vy p.2.1 p.2.2.2.2 ∨ u = vw p.2.1 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [pathVtx]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma card_allPaths (t : ℕ) : (allPaths t).card = t * (t - 1) * t * t * t := by
  let f : (Fin t × Fin t) × (Fin t × Fin t × Fin t) → PathParam t :=
    fun ⟨⟨i₁, i₂⟩, ⟨j₁, l₁, l₂⟩⟩ => (i₁, i₂, j₁, l₁, l₂)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄, a₅⟩⟩ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄, b₅⟩⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  have h1 : allPaths t =
      (((Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 ≠ q.2)) ×ˢ
        (Finset.univ : Finset (Fin t × Fin t × Fin t))).image f := by
    ext ⟨i₁, i₂, j₁, l₁, l₂⟩
    simp only [allPaths, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · intro h
      exact ⟨i₁, i₂, j₁, l₁, l₂, ⟨h, trivial⟩, rfl⟩
    · rintro ⟨a₁, a₂, a₃, a₄, a₅, hne, heq⟩
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact hne.1
  rw [h1, Finset.card_image_of_injective _ hf_inj, Finset.card_product, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have h2 : ((Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 ≠ q.2)).card =
      t * (t - 1) := by
    have hcompl :
        ((Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 ≠ q.2)).card +
        ((Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 = q.2)).card =
        (Finset.univ : Finset (Fin t × Fin t)).card := by
      simpa [ne_eq, add_comm] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t × Fin t)))
          (p := fun q => q.1 = q.2)
    have hdiag : ((Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 = q.2)).card = t := by
      have hbi : (Finset.univ : Finset (Fin t × Fin t)).filter (fun q => q.1 = q.2) =
          (Finset.univ : Finset (Fin t)).image (fun i => (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have huniv : (Finset.univ : Finset (Fin t × Fin t)).card = t * t := by
      simp
    rcases t with _ | t'
    · simp
    · simp only [Nat.succ_sub_one]
      nlinarith
  rw [h2]
  ring

private lemma card_paths_containing_Q (t : ℕ) (Q : Finset (Vtx t)) (hQ : Q.card = 4) :
    ((allPaths t).filter (fun p => Q ⊆ Finset.univ.image (pathVtx p))).card ≤ 2 * t * t := by
  set H := (allPaths t).filter (fun p => Q ⊆ Finset.univ.image (pathVtx p))
  by_cases hH : H.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH]; simp
  obtain ⟨p₀, hp₀⟩ := hH
  obtain ⟨hp₀_all, hp₀_sub⟩ := Finset.mem_filter.mp hp₀
  have hp₀_ne : p₀.1 ≠ p₀.2.1 := (Finset.mem_filter.mp hp₀_all).2
  set a := p₀.1
  set b := p₀.2.1
  set j₀ := p₀.2.2.1
  set l₀ := p₀.2.2.2.1
  set m₀ := p₀.2.2.2.2
  set S := Q.erase v0
  have hS_card : 3 ≤ S.card := by
    dsimp only [S]
    by_cases hv : v0 ∈ Q
    · rw [Finset.card_erase_of_mem hv, hQ]
    · rw [Finset.erase_eq_of_notMem hv, hQ]; omega
  have hS_sub : S ⊆ ({vx a j₀, vw a, vy a l₀, vy b m₀, vw b} : Finset (Vtx t)) := by
    intro u hu
    have huQ : u ∈ Q := Finset.mem_of_mem_erase hu
    have huv : u ≠ v0 := Finset.ne_of_mem_erase hu
    have him := (mem_pathVtx_image_iff p₀ u).mp (hp₀_sub huQ)
    rcases him with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [a, j₀]
    · simp [a]
    · simp [a, l₀]
    · exact absurd rfl huv
    · simp [b, m₀]
    · simp [b]
  have bound_fixed_123 : ∀ (c₁ c₂ c₃ : Fin t),
      (∀ p ∈ H, p.1 = c₁ ∧ p.2.1 = c₂ ∧ p.2.2.1 = c₃) → H.card ≤ t * t := by
    intro c₁ c₂ c₃ hfix
    have hsub : H ⊆ ({c₁} : Finset (Fin t)) ×ˢ ({c₂} : Finset (Fin t)) ×ˢ
        ({c₃} : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ
        (Finset.univ : Finset (Fin t)) := by
      rintro ⟨i₁, i₂, j₁, l₁, l₂⟩ hp
      obtain ⟨rfl, rfl, rfl⟩ := hfix _ hp
      simp
    calc H.card ≤ _ := Finset.card_le_card hsub
      _ = t * t := by simp
  have bound_fixed_134 : ∀ (c₁ c₃ c₄ : Fin t),
      (∀ p ∈ H, p.1 = c₁ ∧ p.2.2.1 = c₃ ∧ p.2.2.2.1 = c₄) → H.card ≤ t * t := by
    intro c₁ c₃ c₄ hfix
    have hsub : H ⊆ ({c₁} : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ
        ({c₃} : Finset (Fin t)) ×ˢ ({c₄} : Finset (Fin t)) ×ˢ
        (Finset.univ : Finset (Fin t)) := by
      rintro ⟨i₁, i₂, j₁, l₁, l₂⟩ hp
      obtain ⟨rfl, rfl, rfl⟩ := hfix _ hp
      simp
    calc H.card ≤ _ := Finset.card_le_card hsub
      _ = t * t := by simp
  have bound_fixed_124_or_215 : ∀ (c₁ c₂ c₄ : Fin t),
      (∀ p ∈ H, (p.1 = c₁ ∧ p.2.1 = c₂ ∧ p.2.2.2.1 = c₄) ∨
                (p.1 = c₂ ∧ p.2.1 = c₁ ∧ p.2.2.2.2 = c₄)) → H.card ≤ 2 * t * t := by
    intro c₁ c₂ c₄ hfix
    set T₁ : Finset (PathParam t) :=
      ({c₁} : Finset (Fin t)) ×ˢ ({c₂} : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ
        ({c₄} : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t))
    set T₂ : Finset (PathParam t) :=
      ({c₂} : Finset (Fin t)) ×ˢ ({c₁} : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)) ×ˢ
        (Finset.univ : Finset (Fin t)) ×ˢ ({c₄} : Finset (Fin t))
    have hsub : H ⊆ T₁ ∪ T₂ := by
      rintro ⟨i₁, i₂, j₁, l₁, l₂⟩ hp
      rcases hfix _ hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Finset.mem_union_left _ (by simp [T₁])
      · exact Finset.mem_union_right _ (by simp [T₂])
    calc H.card ≤ (T₁ ∪ T₂).card := Finset.card_le_card hsub
      _ ≤ T₁.card + T₂.card := Finset.card_union_le _ _
      _ = 2 * t * t := by simp [T₁, T₂]; ring
  by_cases hB : vy b m₀ ∈ S ∨ vw b ∈ S
  · have hA : vx a j₀ ∈ S ∨ vw a ∈ S ∨ vy a l₀ ∈ S := by
      by_contra hnoA
      push Not at hnoA
      have hsubB : S ⊆ ({vy b m₀, vw b} : Finset (Vtx t)) := by
        intro u hu
        have := hS_sub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact absurd hu hnoA.1
        · exact absurd hu hnoA.2.1
        · exact absurd hu hnoA.2.2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle : S.card ≤ 2 :=
        (Finset.card_le_card hsubB).trans Finset.card_le_two
      omega
    have hpair : ∀ p ∈ H, (p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a) := by
      intro p hp
      obtain ⟨_, hp_sub⟩ := Finset.mem_filter.mp hp
      have ha_mem : a = p.1 ∨ a = p.2.1 := by
        rcases hA with h1 | h2 | h3
        · have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase h1))
          simp [vx, vw, vy, v0] at hm; exact Or.inl hm.1
        · have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase h2))
          simp [vx, vw, vy, v0] at hm; exact hm
        · have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase h3))
          simp [vx, vw, vy, v0] at hm
          rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hb_mem : b = p.1 ∨ b = p.2.1 := by
        rcases hB with h1 | h2
        · have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase h1))
          simp [vx, vw, vy, v0] at hm
          rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        · have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase h2))
          simp [vx, vw, vy, v0] at hm; exact hm
      rcases ha_mem with h1 | h1 <;> rcases hb_mem with h2 | h2
      · exact absurd (h1.trans h2.symm) hp₀_ne
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact absurd (h1.trans h2.symm) hp₀_ne
    have hnonw : vx a j₀ ∈ S ∨ vy a l₀ ∈ S ∨ vy b m₀ ∈ S := by
      by_contra hno
      push Not at hno
      have hsubW : S ⊆ ({vw a, vw b} : Finset (Vtx t)) := by
        intro u hu
        have := hS_sub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact absurd hu hno.1
        · exact Or.inl rfl
        · exact absurd hu hno.2.1
        · exact absurd hu hno.2.2
        · exact Or.inr rfl
      have hle : S.card ≤ 2 := (Finset.card_le_card hsubW).trans Finset.card_le_two
      omega
    rcases hnonw with hx_mem | hya_mem | hyb_mem
    · have hle := bound_fixed_123 a b j₀ (by
        intro p hp
        obtain ⟨_, hp_sub⟩ := Finset.mem_filter.mp hp
        have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase hx_mem))
        simp [vx, vw, vy, v0] at hm
        rcases hpair p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2, hm.2.symm⟩
        · exact absurd (hm.1.trans h1) hp₀_ne)
      nlinarith
    · apply bound_fixed_124_or_215 a b l₀
      intro p hp
      obtain ⟨_, hp_sub⟩ := Finset.mem_filter.mp hp
      have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase hya_mem))
      simp [vx, vw, vy, v0] at hm
      rcases hpair p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hm with ⟨_, hl⟩ | ⟨ha2, _⟩
        · exact Or.inl ⟨h1, h2, hl.symm⟩
        · exact absurd (ha2.trans h2) hp₀_ne
      · rcases hm with ⟨ha1, _⟩ | ⟨_, hl⟩
        · exact absurd (ha1.trans h1) hp₀_ne
        · exact Or.inr ⟨h1, h2, hl.symm⟩
    · apply bound_fixed_124_or_215 b a m₀
      intro p hp
      obtain ⟨_, hp_sub⟩ := Finset.mem_filter.mp hp
      have hm := (mem_pathVtx_image_iff p _).mp (hp_sub (Finset.mem_of_mem_erase hyb_mem))
      simp [vx, vw, vy, v0] at hm
      rcases hpair p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hm with ⟨hb1, _⟩ | ⟨_, hl⟩
        · exact absurd (hb1.trans h1) hp₀_ne.symm
        · exact Or.inr ⟨h1, h2, hl.symm⟩
      · rcases hm with ⟨_, hl⟩ | ⟨hb2, _⟩
        · exact Or.inl ⟨h1, h2, hl.symm⟩
        · exact absurd (hb2.trans h2) hp₀_ne.symm
  · push Not at hB
    have hsubA : S ⊆ ({vx a j₀, vw a, vy a l₀} : Finset (Vtx t)) := by
      intro u hu
      have := hS_sub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hu hB.1
      · exact absurd hu hB.2
    have hcardA : ({vx a j₀, vw a, vy a l₀} : Finset (Vtx t)).card ≤ 3 := by
      calc ({vx a j₀, vw a, vy a l₀} : Finset (Vtx t)).card
          ≤ ({vw a, vy a l₀} : Finset (Vtx t)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl
    have heqA : S = {vx a j₀, vw a, vy a l₀} :=
      Finset.eq_of_subset_of_card_le hsubA (by omega)
    have hx_mem : vx a j₀ ∈ Q :=
      Finset.mem_of_mem_erase (a := v0) (by change vx a j₀ ∈ S; rw [heqA]; simp)
    have hy_mem : vy a l₀ ∈ Q :=
      Finset.mem_of_mem_erase (a := v0) (by change vy a l₀ ∈ S; rw [heqA]; simp)
    have hle := bound_fixed_134 a j₀ l₀ (by
      intro p hp
      obtain ⟨hp_all, hp_sub⟩ := Finset.mem_filter.mp hp
      have hp_ne : p.1 ≠ p.2.1 := (Finset.mem_filter.mp hp_all).2
      have hxm := (mem_pathVtx_image_iff p _).mp (hp_sub hx_mem)
      simp [vx, vw, vy, v0] at hxm
      have hym := (mem_pathVtx_image_iff p _).mp (hp_sub hy_mem)
      simp [vx, vw, vy, v0] at hym
      rcases hym with ⟨_, hl⟩ | ⟨ha2, _⟩
      · exact ⟨hxm.1.symm, hxm.2.symm, hl.symm⟩
      · exact absurd (hxm.1.symm.trans ha2) hp_ne)
    nlinarith

theorem main_proof : type_of% @OMA.S_mo_325977.main := by
  intro hmain
  obtain ⟨C, N, hCN⟩ := hmain 4 (by omega)
  set t := max N (8 * C + 10)
  have ht2 : 2 ≤ t := le_trans (by omega) (le_max_right N (8 * C + 10))
  have htN : N ≤ t := le_max_left _ _
  have htC : 8 * C + 10 ≤ t := le_max_right _ _
  set n := Fintype.card (Vtx t)
  have hn_eq : n = 1 + t + t * t + t * t := by
    simp [n, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hn_ge : N ≤ n := by nlinarith
  let e : Vtx t ≃ Fin n := Fintype.equivFin (Vtx t)
  let G : SimpleGraph (Fin n) := (graphVtx t).comap e.symm
  have hG_planar : IsPlanar G := by
    refine ⟨fun x => posVtx t (e.symm x), ?_, ?_, ?_⟩
    · exact (posVtx_injective t).comp e.symm.injective
    · intro u v w huv
      exact posVtx_not_in_openSegment t (e.symm u) (e.symm v) (e.symm w) huv
    · intro u v a b huv hab hne
      apply openSegment_edge_disj t (e.symm u) (e.symm v) (e.symm a) (e.symm b) huv hab
      intro heq
      apply hne
      have := congrArg (Sym2.map e) heq
      simpa [Sym2.map_mk] using this
  obtain ⟨F, hFcard, hFsize, hFhit⟩ := hCN n hn_ge G hG_planar
  set Fv : Finset (Finset (Vtx t)) := F.image (fun Q => Q.image e.symm)
  have hFv_card : Fv.card ≤ F.card := Finset.card_image_le
  have hcover : allPaths t ⊆ Fv.biUnion (fun Qv =>
      (allPaths t).filter (fun p => Qv ⊆ Finset.univ.image (pathVtx p))) := by
    intro p hp
    have hp_ne : p.1 ≠ p.2.1 := (Finset.mem_filter.mp hp).2
    let pFin : Fin (2 * 4 - 2) → Fin n := fun i => e (pathVtx p i)
    have hp_path : IsVertexPath G pFin := by
      refine ⟨e.injective.comp (pathVtx_injective hp_ne), ?_⟩
      intro i hi
      show (graphVtx t).Adj (e.symm (e (pathVtx p ⟨i, _⟩))) (e.symm (e (pathVtx p ⟨i + 1, _⟩)))
      simp only [Equiv.symm_apply_apply]
      exact pathVtx_adj p i hi
    obtain ⟨Q, hQF, hQsub⟩ := hFhit pFin hp_path
    rw [Finset.mem_biUnion]
    refine ⟨Q.image e.symm, Finset.mem_image_of_mem _ hQF, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
    intro u hu
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hu
    have hxim := hQsub hxQ
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxim
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simpa [pFin] using congrArg e.symm hi
  have hcount : (allPaths t).card ≤ Fv.card * (2 * t * t) := by
    calc (allPaths t).card
        ≤ (Fv.biUnion (fun Qv =>
            (allPaths t).filter (fun p => Qv ⊆ Finset.univ.image (pathVtx p)))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ Qv ∈ Fv, ((allPaths t).filter (fun p => Qv ⊆ Finset.univ.image (pathVtx p))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _Qv ∈ Fv, (2 * t * t) := by
          apply Finset.sum_le_sum
          intro Qv hQv
          obtain ⟨Q, hQF, rfl⟩ := Finset.mem_image.mp hQv
          have hcard4 : (Q.image e.symm).card = 4 := by
            rw [Finset.card_image_of_injective _ e.symm.injective]
            exact hFsize Q hQF
          exact card_paths_containing_Q t (Q.image e.symm) hcard4
      _ = Fv.card * (2 * t * t) := by simp
  rw [card_allPaths] at hcount
  have hF_le : Fv.card ≤ C * (1 + t + t * t + t * t) := by
    calc Fv.card ≤ F.card := hFv_card
      _ ≤ C * n := hFcard
      _ = C * (1 + t + t * t + t * t) := by rw [hn_eq]
  have hfinal : t * (t - 1) * t * t * t ≤ C * (1 + t + t * t + t * t) * (2 * t * t) :=
    hcount.trans (Nat.mul_le_mul_right _ hF_le)
  have hfinal_z : (t : ℤ) * ((t : ℤ) - 1) * t * t * t ≤
      (C : ℤ) * (1 + t + t * t + t * t) * (2 * t * t) := by
    have hsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    have := Nat.cast_le (α := ℤ).mpr hfinal
    push_cast [hsub] at this
    exact this
  have htz : (2 : ℤ) ≤ t := by exact_mod_cast ht2
  have htCz : 8 * (C : ℤ) + 10 ≤ t := by exact_mod_cast htC
  have hCz : (0 : ℤ) ≤ C := by positivity
  have h1 : (t : ℤ) * ((t : ℤ) - 1) * t ≤ 2 * (C : ℤ) * (1 + t + t * t + t * t) := by
    have hpos : (0 : ℤ) < (t : ℤ) * t := by nlinarith
    nlinarith
  nlinarith

end OMA.P_mo_325977

theorem OMA.solution : type_of% @OMA.S_mo_325977.main :=
  OMA.P_mo_325977.main_proof
