import OMAStatements.S_mo_131787
import Mathlib

/-!
# LCA closure of `k` vertices in a rooted tree has size `≤ 2k - 1` (MathOverflow 131787)

Proves `OMA.S_mo_131787.main`:
1. In any meet-semilattice whose principal ideals `Set.Iic x` are chains,
   `(a ⊓ b) ⊓ c = a ⊓ b ∨ (a ⊓ b) ⊓ c = b ⊓ c`, so `lcaStep (lcaStep T) = lcaStep T`
   and `lcaStep^[m] S ⊆ lcaStep S` for all `m`.
2. Removing any element `x` from `S` with `|S| ≥ 2` shows `lcaStep S ⊆ lcaStep (S.erase x) ∪ {x, m₀}`
   where `m₀` is the maximum of `{x ⊓ y | y ∈ S.erase x}` in the chain `Set.Iic x`,
   giving `(lcaStep S).card ≤ 2 * S.card - 1` by induction on `S.card`.
-/

namespace OMA.P_mo_131787

private lemma inf_assoc_chain {α : Type} [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (a b c : α) :
    (a ⊓ b) ⊓ c = a ⊓ b ∨ (a ⊓ b) ⊓ c = b ⊓ c := by
  have hab : a ⊓ b ∈ Set.Iic b := inf_le_right
  have hbc : b ⊓ c ∈ Set.Iic b := inf_le_left
  rcases (hchain b).total hab hbc with hle | hle
  · left
    exact le_antisymm inf_le_left (le_inf le_rfl (le_trans hle inf_le_right))
  · right
    have h1 : (a ⊓ b) ⊓ c ≤ b ⊓ c := inf_le_inf_right c inf_le_right
    have h2 : b ⊓ c ≤ (a ⊓ b) ⊓ c := le_inf hle inf_le_right
    exact le_antisymm h1 h2

private lemma lcaStep_idemp {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (T : Finset α) :
    OMA.S_mo_131787.lcaStep (OMA.S_mo_131787.lcaStep T) = OMA.S_mo_131787.lcaStep T := by
  apply Finset.Subset.antisymm
  · intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact h1
    · rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have mem_closure : ∀ x y, x ∈ OMA.S_mo_131787.lcaStep T → y ∈ OMA.S_mo_131787.lcaStep T →
          x ⊓ y ∈ OMA.S_mo_131787.lcaStep T := by
        intro x y hx hy
        simp only [OMA.S_mo_131787.lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx hy
        have step3 : ∀ a b c : α, a ∈ T → b ∈ T → c ∈ T →
            (a ⊓ b) ⊓ c ∈ OMA.S_mo_131787.lcaStep T := by
          intro a b c ha hb hc
          rcases inf_assoc_chain hchain a b c with heq | heq
          · rw [heq]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
          · rw [heq]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr ⟨hb, hc⟩, rfl⟩)
        rcases hx with hxT | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · rcases hy with hyT | ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxT, hyT⟩, rfl⟩)
          · rw [inf_comm]; exact step3 c d x hc hd hxT
        · rcases hy with hyT | ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩
          · exact step3 a b y ha hb hyT
          · rcases inf_assoc_chain hchain a b (c ⊓ d) with heq | heq
            · rw [heq]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
            · rw [heq, inf_comm]; exact step3 c d b hc hd hb
      exact mem_closure u v hu hv
  · intro z hz
    exact Finset.mem_union_left _ hz

private lemma lcaStep_iter_sub {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    ∀ m : ℕ, OMA.S_mo_131787.lcaStep^[m] S ⊆ OMA.S_mo_131787.lcaStep S
  | 0 => fun _ hx => Finset.mem_union_left _ hx
  | 1 => le_rfl
  | m + 2 => by
    rw [Function.iterate_succ_apply']
    have ih := lcaStep_iter_sub hchain S (m + 1)
    have hmono : ∀ {A B : Finset α}, A ⊆ B → OMA.S_mo_131787.lcaStep A ⊆ OMA.S_mo_131787.lcaStep B := by
      intro A B hAB z hz
      simp only [OMA.S_mo_131787.lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz ⊢
      rcases hz with h | ⟨p, hp, rfl⟩
      · exact Or.inl (hAB h)
      · exact Or.inr ⟨p, ⟨hAB hp.1, hAB hp.2⟩, rfl⟩
    exact le_trans (hmono ih) (by rw [lcaStep_idemp hchain])

private lemma exists_max_meet {α : Type} [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (x : α) :
    ∀ T : Finset α, T.Nonempty → ∃ y0 ∈ T, ∀ y ∈ T, x ⊓ y ≤ x ⊓ y0 := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · rintro ⟨a, ha⟩; exact False.elim (Finset.notMem_empty a ha)
  · intro a s ha ih _
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨y0, hy0, hmax⟩
      rcases (hchain x).total (inf_le_left : x ⊓ a ≤ x) (inf_le_left : x ⊓ y0 ≤ x) with hle | hle
      · refine ⟨y0, Finset.mem_insert_of_mem hy0, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hle
        · exact hmax y hys
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact le_rfl
        · exact le_trans (hmax y hys) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      intro y hy
      rw [Finset.mem_singleton.mp hy]

private lemma lcaStep_card_bound {α : Type} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) :
    ∀ (k : ℕ) (S : Finset α), S.card = k → S.Nonempty →
      (OMA.S_mo_131787.lcaStep S).card ≤ 2 * k - 1
  | 0, _, hk, hne => by simp [Finset.card_eq_zero.mp hk] at hne
  | 1, S, hk, _ => by
    rcases Finset.card_eq_one.mp hk with ⟨x, rfl⟩
    have hsub : OMA.S_mo_131787.lcaStep {x} = {x} := by
      ext z; simp [OMA.S_mo_131787.lcaStep]
    rw [hsub, Finset.card_singleton]
  | k + 2, S, hk, hne => by
    rcases hne with ⟨x, hx⟩
    let S' := S.erase x
    have hS'_card : S'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hx, hk]; rfl
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_max_meet hchain x S' hS'_ne with ⟨y0, hy0, hmax_y⟩
    let m0 : α := x ⊓ y0
    have hmax : ∀ y ∈ S', x ⊓ y ≤ m0 := hmax_y
    have hsub : OMA.S_mo_131787.lcaStep S ⊆
        insert x (insert m0 (OMA.S_mo_131787.lcaStep S')) := by
      intro z hz
      simp only [OMA.S_mo_131787.lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz
      rcases hz with hzS | ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      · by_cases hzx : z = x
        · subst hzx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hzx, hzS⟩)))
      · have handle_xy : ∀ y ∈ S', x ⊓ y ∈ insert x (insert m0 (OMA.S_mo_131787.lcaStep S')) := by
          intro y hy
          have hle_m0 : x ⊓ y ≤ m0 := hmax y hy
          rcases eq_or_lt_of_le hle_m0 with heq | hlt
          · rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hcomp := (hchain y0).total
              (inf_le_left : y0 ⊓ y ≤ y0)
              (inf_le_right : m0 ≤ y0)
            have heq_y0y : x ⊓ y = y0 ⊓ y := by
              rcases hcomp with h1 | h2
              · apply le_antisymm
                · exact le_inf (le_trans hle_m0 inf_le_right) inf_le_right
                · exact le_inf (le_trans h1 inf_le_left) inf_le_right
              · have h_m0_le : m0 ≤ x ⊓ y :=
                  le_inf inf_le_left (le_trans h2 inf_le_right)
                exact False.elim (lt_irrefl _ (lt_of_lt_of_le hlt h_m0_le))
            rw [heq_y0y]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(y0, y), Finset.mem_product.mpr ⟨hy0, hy⟩, rfl⟩)))
        by_cases hux : u = x <;> by_cases hvx : v = x
        · subst hux hvx; simp
        · subst hux; exact handle_xy v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
        · subst hvx; rw [inf_comm]; exact handle_xy u (Finset.mem_erase.mpr ⟨hux, hu⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hux, hu⟩, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩, rfl⟩)))
    have ih := lcaStep_card_bound hchain (k + 1) S' hS'_card hS'_ne
    have hcard := Finset.card_le_card hsub
    have h2 : (insert x (insert m0 (OMA.S_mo_131787.lcaStep S'))).card ≤
        (OMA.S_mo_131787.lcaStep S').card + 2 := by
      have c1 := Finset.card_insert_le x (insert m0 (OMA.S_mo_131787.lcaStep S'))
      have c2 := Finset.card_insert_le m0 (OMA.S_mo_131787.lcaStep S')
      omega
    omega

end OMA.P_mo_131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hchain S hSne m
  have h1 := Finset.card_le_card (OMA.P_mo_131787.lcaStep_iter_sub hchain S m)
  have h2 := OMA.P_mo_131787.lcaStep_card_bound hchain S.card S rfl hSne
  exact le_trans h1 h2
