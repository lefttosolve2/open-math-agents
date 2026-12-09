import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Horizontal unit strips in a squared rectangle of integer height. A tile is recorded
by its lower and upper levels. Its width is their difference. -/
namespace TriLower.SquareProfile

abbrev Edge := ℕ × ℕ

def width (e : Edge) : ℕ := e.2 - e.1

def levels (S : Finset Edge) : Finset ℕ := S.image Prod.fst ∪ S.image Prod.snd

def starts (S : Finset Edge) (k : ℕ) := S.filter (fun e => e.1 = k)

def ends (S : Finset Edge) (k : ℕ) := S.filter (fun e => e.2 = k)

def row (S : Finset Edge) (k : ℕ) := S.filter (fun e => e.1 ≤ k ∧ k < e.2)

structure Profile (S : Finset Edge) (H W : ℕ) : Prop where
  height_pos : 0 < H
  width_pos : 0 < W
  bounded : ∀ e ∈ S, e.1 < e.2 ∧ e.2 ≤ H
  distinct : ∀ e ∈ S, ∀ f ∈ S, width e = width f → e = f
  row_sum : ∀ k < H, ∑ e ∈ row S k, width e = W

variable {S : Finset Edge} {H W k : ℕ}

theorem Profile.balance (P : Profile S H W) (hk : 0 < k) (hH : k < H) :
    ∑ e ∈ starts S k, width e = ∑ e ∈ ends S k, width e := by
  have step (e : Edge) (he : e ∈ S) :
      (if e.1 ≤ k-1 ∧ k-1 < e.2 then width e else 0) +
        (if e.1 = k then width e else 0) =
      (if e.1 ≤ k ∧ k < e.2 then width e else 0) +
        (if e.2 = k then width e else 0) := by
    have h := (P.bounded e he).1
    split_ifs <;> omega
  have h := Finset.sum_congr rfl step
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at h
  change (∑ e ∈ row S (k-1), width e) + (∑ e ∈ starts S k, width e) =
    (∑ e ∈ row S k, width e) + (∑ e ∈ ends S k, width e) at h
  rw [P.row_sum (k-1) (by omega), P.row_sum k hH] at h
  exact Nat.add_left_cancel h

/-- Kirchhoff's law in height coordinates: each internal height is the average
of the heights of its incident neighbors. -/
theorem Profile.kirchhoff (P : Profile S H W) (hk : 0 < k) (hH : k < H) :
    ((starts S k).card + (ends S k).card) * k =
      (∑ e ∈ starts S k, e.2) + (∑ e ∈ ends S k, e.1) := by
  have a : ∑ e ∈ starts S k, (width e + k) = ∑ e ∈ starts S k, e.2 := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨es,ek⟩ := Finset.mem_filter.mp he
    have h := (P.bounded e es).1
    unfold width
    omega
  have b : ∑ e ∈ ends S k, (width e + e.1) = ∑ _e ∈ ends S k, k := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨es,ek⟩ := Finset.mem_filter.mp he
    have h := (P.bounded e es).1
    unfold width
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at a b
  have h := P.balance hk hH
  rw [Nat.add_mul]
  omega

private theorem Profile.row_nonempty (P : Profile S H W) (hk : k < H) : (row S k).Nonempty := by
  by_contra! hempty
  have h := P.row_sum k hk
  rw [hempty, Finset.sum_empty] at h
  exact (Nat.ne_of_gt P.width_pos) h.symm

theorem Profile.bottom (P : Profile S H W) : (starts S 0).Nonempty := by
  obtain ⟨e, he⟩ := P.row_nonempty P.height_pos
  obtain ⟨eh, hlo, _⟩ := Finset.mem_filter.mp he
  exact ⟨e, Finset.mem_filter.mpr ⟨eh, by omega⟩⟩

theorem Profile.top (P : Profile S H W) : (ends S H).Nonempty := by
  have hp := P.height_pos
  obtain ⟨e, he⟩ := P.row_nonempty (show H-1 < H by omega)
  obtain ⟨eh, _, hhi⟩ := Finset.mem_filter.mp he
  have hb := (P.bounded e eh).2
  exact ⟨e, Finset.mem_filter.mpr ⟨eh, by omega⟩⟩

theorem mem_levels_iff : k ∈ levels S ↔ (starts S k).Nonempty ∨ (ends S k).Nonempty := by
  simp [levels, starts, ends, Finset.Nonempty]

theorem Profile.levels_card_ge_two (P : Profile S H W) : 2 ≤ (levels S).card :=
  Finset.one_lt_card.mpr ⟨0, mem_levels_iff.mpr (.inl P.bottom), H,
    mem_levels_iff.mpr (.inr P.top), P.height_pos.ne⟩

theorem Profile.level_le (P : Profile S H W) (h : k ∈ levels S) : k ≤ H := by
  rcases mem_levels_iff.mp h with ⟨e,he⟩ | ⟨e,he⟩
  · obtain ⟨he,hk⟩ := Finset.mem_filter.mp he
    obtain ⟨a,b⟩ := P.bounded e he
    omega
  · obtain ⟨he,hk⟩ := Finset.mem_filter.mp he
    exact hk ▸ (P.bounded e he).2

theorem Profile.internal (P : Profile S H W) (hl : k ∈ levels S) (hk : 0 < k) (hH : k < H) :
    (starts S k).Nonempty ∧ (ends S k).Nonempty ∧
      3 ≤ (starts S k).card + (ends S k).card := by
  have sum_pos (T : Finset Edge) (hs : T ⊆ S) :
      0 < ∑ e ∈ T, width e ↔ T.Nonempty := by
    constructor
    · intro h
      by_contra! he
      simp [he] at h
    · intro h
      exact Finset.sum_pos (fun e he => Nat.sub_pos_of_lt (P.bounded e (hs he)).1) h
  have bb := P.balance hk hH
  have iffne : (starts S k).Nonempty ↔ (ends S k).Nonempty := by
    rw [← sum_pos (starts S k) (Finset.filter_subset _ _),
      ← sum_pos (ends S k) (Finset.filter_subset _ _), bb]
  have ha : (starts S k).Nonempty := (mem_levels_iff.mp hl).elim id iffne.mpr
  have hb := iffne.mp ha
  refine ⟨ha,hb,?_⟩
  have ca := Finset.card_pos.mpr ha
  have cb := Finset.card_pos.mpr hb
  by_contra! small
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (starts S k).card = 1 by omega)
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp (show (ends S k).card = 1 by omega)
  have me : e ∈ starts S k := he ▸ Finset.mem_singleton_self _
  have mf : f ∈ ends S k := hf ▸ Finset.mem_singleton_self _
  obtain ⟨es,ek⟩ := Finset.mem_filter.mp me
  obtain ⟨fs,fk⟩ := Finset.mem_filter.mp mf
  simp [he,hf] at bb
  obtain rfl := P.distinct e es f fs bb
  have b := (P.bounded e es).1
  omega

/-- Each square contributes two incidences. Each interior occupied level contributes
at least three, because equality of one incoming and one outgoing width is forbidden. -/
theorem Profile.levels_card_bound (P : Profile S H W) :
    3 * (levels S).card ≤ 2 * S.card + 4 := by
  have bot : 0 ∈ levels S := mem_levels_iff.mpr (.inl P.bottom)
  have top : H ∈ levels S := mem_levels_iff.mpr (.inr P.top)
  have first : S.card = ∑ j ∈ levels S, (starts S j).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  have last : S.card = ∑ j ∈ levels S, (ends S j).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd he))
  have h := Finset.sum_le_sum (s := levels S) (f := fun _ => 3)
    (g := fun j => (starts S j).card + (ends S j).card + (if j=0 then 2 else 0) +
      (if j=H then 2 else 0)) (by
      intro j hj
      by_cases b : j=0
      · subst j
        have h := Finset.card_pos.mpr P.bottom
        simp
        omega
      by_cases t : j=H
      · subst j
        have h := Finset.card_pos.mpr P.top
        simp
        omega
      have h := (P.internal hj (by omega) (lt_of_le_of_ne (P.level_le hj) t)).2.2
      omega)
  simp only [Finset.sum_add_distrib, ← first, ← last, Finset.sum_const, smul_eq_mul] at h
  simp [bot,top] at h
  omega

theorem Profile.levels_card_le_six (P : Profile S H W) (h : S.card ≤ 8) : (levels S).card ≤ 6 := by
  have := P.levels_card_bound
  omega

end TriLower.SquareProfile
