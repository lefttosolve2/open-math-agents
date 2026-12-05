import OMAStatements.S_mo_127878

-- Problem: Cogrowth and value of its series at the critical exponent
-- Upstream: formal-conjectures statements/mo-127878.lean:0 (declaration OMA.S_mo_127878.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

namespace OMA.P127878


open FreeGroup

variable {k : ℕ}

abbrev A (k : ℕ) := Fin k × Bool

def ok (a : A k) (w : List (A k)) : Prop := ∀ b ∈ w.head?, a.1 = b.1 → a.2 = b.2

instance (a : A k) (w : List (A k)) : Decidable (ok a w) := by
  unfold ok; infer_instance

def R (k : ℕ) : ℕ → Finset (List (A k))
  | 0 => {[]}
  | n + 1 => (R k n).biUnion (fun w => (Finset.univ.filter (fun a => ok a w)).image (fun a => a :: w))

theorem isReduced_cons (a : A k) (w : List (A k)) :
    FreeGroup.IsReduced (a :: w) ↔ ok a w ∧ FreeGroup.IsReduced w := by
  unfold FreeGroup.IsReduced ok
  exact List.isChain_cons

theorem mem_R : ∀ (n : ℕ) (L : List (A k)), L ∈ R k n ↔ L.length = n ∧ FreeGroup.IsReduced L
  | 0, L => by
    cases L with
    | nil => simp [R]
    | cons a w => simp [R]
  | n + 1, L => by
    cases L with
    | nil => simp [R]
    | cons a w =>
      simp only [R, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, List.length_cons, add_left_inj, isReduced_cons, mem_R n]
      constructor
      · rintro ⟨w', ⟨hl, hr⟩, a', ha', he⟩
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hl, ha', hr⟩
      · rintro ⟨hl, ha, hr⟩
        exact ⟨w, ⟨hl, hr⟩, a, ha, rfl⟩

theorem card_filter_nil : (Finset.univ.filter (fun a : A k => ok a [])).card = 2 * k := by
  simp [ok, Finset.filter_true_of_mem, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem card_filter_cons (b : A k) (w : List (A k)) :
    (Finset.univ.filter (fun a : A k => ok a (b :: w))).card = 2 * k - 1 := by
  have h : Finset.univ.filter (fun a : A k => ok a (b :: w)) = Finset.univ.erase (b.1, !b.2) := by
    ext ⟨x, y⟩
    obtain ⟨b1, b2⟩ := b
    simp only [ok, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Prod.mk.injEq,
      and_true]
    cases y <;> cases b2 <;> simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem card_R_succ (n : ℕ) :
    (R k (n + 1)).card = ∑ w ∈ R k n, (Finset.univ.filter (fun a : A k => ok a w)).card := by
  rw [R, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  · intro w _ w' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨a', _, he⟩ := h2
    simp only [List.cons.injEq] at he
    exact hne he.2.symm

theorem card_R_one : (R k 1).card = 2 * k := by
  rw [card_R_succ]; simp [R, card_filter_nil]

theorem card_R_pos (m : ℕ) : (R k (m + 1)).card = 2 * k * (2 * k - 1) ^ m := by
  induction m with
  | zero => simp [card_R_one]
  | succ m ih =>
    rw [card_R_succ, Finset.sum_congr rfl (g := fun _ => 2 * k - 1), Finset.sum_const, smul_eq_mul,
      ih, pow_succ]
    · ring
    · intro w hw
      rw [mem_R] at hw
      cases w with
      | nil => simp at hw
      | cons b w => exact card_filter_cons b w

theorem image_toWord (n : ℕ) :
    toWord '' {g : FreeGroup (Fin k) | g.norm = n} = ↑(R k n) := by
  ext L
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, mem_R]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, isReduced_toWord⟩
  · rintro ⟨hl, hr⟩
    refine ⟨mk L, ?_, ?_⟩
    · rw [FreeGroup.norm, toWord_mk, isReduced_iff_reduce_eq.mp hr, hl]
    · rw [toWord_mk, isReduced_iff_reduce_eq.mp hr]

end OMA.P127878

open FreeGroup OMA.P127878 in
theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← Set.ncard_image_of_injective _ toWord_injective, image_toWord, Set.ncard_coe_finset,
    card_R_pos]
  simp
