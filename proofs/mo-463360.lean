import OMAStatements.S_mo_463360

-- Problem: How many simplicial spheres with n vertices and N facets? (MathOverflow 463360)
-- Upstream: statements/mo-463360.lean (declaration OMA.S_mo_463360.main)
-- Credit: @oddscope11


open Finset

namespace OMA.K463360

variable {V : Type} [DecidableEq V] {p : ℕ}

/-- The facet spanned by a tuple of vertices. -/
def im (t : Fin p → V) : Finset V := univ.image t

theorem mem_im {t : Fin p → V} {x : V} : x ∈ im t ↔ ∃ i, t i = x := by simp [im]

theorem mem_im_update {t : Fin p → V} {j : Fin p} {v x : V} :
    x ∈ im (Function.update t j v) ↔ x = v ∨ ∃ i, i ≠ j ∧ t i = x := by
  rw [mem_im]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i = j
    · left
      rw [h, Function.update_self]
    · right
      exact ⟨i, h, by rw [Function.update_of_ne h]⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨j, by rw [Function.update_self]⟩
    · exact ⟨i, by rw [Function.update_of_ne hi]⟩

theorem im_card {t : Fin p → V} (ht : Function.Injective t) : (im t).card = p := by
  rw [im, card_image_of_injective _ ht, card_univ, Fintype.card_fin]

theorem update_inj {t : Fin p → V} (ht : Function.Injective t) {j : Fin p} {v : V}
    (hv : v ∉ im t) : Function.Injective (Function.update t j v) := by
  intro a b hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd (mem_im.2 ⟨b, hab.symm⟩) hv
  · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
    exact absurd (mem_im.2 ⟨a, hab⟩) hv
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact ht hab

/-- The facets inside `t` after stacking `v` on `t` and then the vertices of the list, each on a
facet containing the previous one. -/
def D (t : Fin p → V) (v : V) : List (Fin p × V) → Finset (Finset V)
  | [] => univ.image fun j => im (Function.update t j v)
  | (k, v') :: L => ((univ.erase k).image fun j => im (Function.update t j v)) ∪
      D (Function.update t k v) v' L

def verts (v : V) (L : List (Fin p × V)) : List V := v :: L.map Prod.snd

/-- All vertices of `D` are in `t` or fresh. -/
theorem D_sub (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V), ∀ s ∈ D t v L, ∀ x ∈ s,
    x ∈ im t ∨ x ∈ verts v L := by
  induction L with
  | nil =>
    intro t v s hs x hx
    simp only [D, mem_image, mem_univ, true_and] at hs
    obtain ⟨j, rfl⟩ := hs
    rcases mem_im_update.1 hx with rfl | ⟨i, -, rfl⟩
    · right; simp [verts]
    · left; exact mem_im.2 ⟨i, rfl⟩
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v s hs x hx
    rw [D, mem_union] at hs
    rcases hs with hs | hs
    · simp only [mem_image] at hs
      obtain ⟨j, -, rfl⟩ := hs
      rcases mem_im_update.1 hx with rfl | ⟨i, -, rfl⟩
      · right; simp [verts]
      · left; exact mem_im.2 ⟨i, rfl⟩
    · rcases ih _ _ s hs x hx with h | h
      · rcases mem_im_update.1 h with rfl | ⟨i, -, rfl⟩
        · right; simp [verts]
        · left; exact mem_im.2 ⟨i, rfl⟩
      · right
        simp only [verts, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h

/-- Freshness: the listed vertices are distinct and not in `t`. -/
def Fresh (t : Fin p → V) (v : V) (L : List (Fin p × V)) : Prop :=
  (verts v L).Nodup ∧ ∀ x ∈ verts v L, x ∉ im t

theorem Fresh.head {t : Fin p → V} {v : V} {L : List (Fin p × V)} (h : Fresh t v L) : v ∉ im t :=
  h.2 v (by simp [verts])

theorem Fresh.tail {t : Fin p → V} {v v' : V} {k : Fin p} {L : List (Fin p × V)}
    (h : Fresh t v ((k, v') :: L)) : Fresh (Function.update t k v) v' L := by
  obtain ⟨hn, hm⟩ := h
  have hsub : ∀ x ∈ verts v' L, x ∈ verts v ((k, v') :: L) := by
    intro x hx
    simp only [verts, List.map_cons, List.mem_cons] at hx ⊢
    exact Or.inr hx
  have hn' : v ∉ verts v' L ∧ (verts v' L).Nodup := by
    have := List.nodup_cons.1 (show (v :: verts v' L).Nodup from hn)
    exact this
  refine ⟨hn'.2, fun x hx hxi => ?_⟩
  rcases mem_im_update.1 hxi with rfl | ⟨i, -, rfl⟩
  · exact hn'.1 hx
  · exact hm _ (hsub _ hx) (mem_im.2 ⟨i, rfl⟩)

theorem Fresh.ne {t : Fin p → V} {v v' : V} {k : Fin p} {L : List (Fin p × V)}
    (h : Fresh t v ((k, v') :: L)) : v ∉ verts v' L :=
  (List.nodup_cons.1 (show (v :: verts v' L).Nodup from h.1)).1

theorem D_card (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V), Function.Injective t →
    Fresh t v L → ∀ s ∈ D t v L, s.card = p := by
  induction L with
  | nil =>
    intro t v ht hf s hs
    simp only [D, mem_image, mem_univ, true_and] at hs
    obtain ⟨j, rfl⟩ := hs
    exact im_card (update_inj ht hf.head)
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v ht hf s hs
    rw [D, mem_union] at hs
    rcases hs with hs | hs
    · simp only [mem_image] at hs
      obtain ⟨j, -, rfl⟩ := hs
      exact im_card (update_inj ht hf.head)
    · exact ih _ _ (update_inj ht hf.head) hf.tail s hs

/-- The vertex across the ridge of `t` opposite to the index `j`. -/
def opp (t : Fin p → V) (v : V) : List (Fin p × V) → Fin p → V
  | [], _ => v
  | (k, v') :: L, j => if j = k then opp (Function.update t k v) v' L k else v

theorem opp_mem (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V) (j : Fin p),
    opp t v L j ∈ verts v L := by
  induction L with
  | nil => intro t v j; simp [opp, verts]
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v j
    rw [opp]
    split_ifs with h
    · have := ih (Function.update t k v) v' k
      simp only [verts, List.map_cons, List.mem_cons] at this ⊢
      exact Or.inr this
    · simp [verts]

theorem not_mem_update {t : Fin p → V} (ht : Function.Injective t) {v : V} (hv : v ∉ im t)
    (i : Fin p) : t i ∉ im (Function.update t i v) := by
  intro h
  rcases mem_im_update.1 h with h | ⟨j, hj, h⟩
  · exact hv (mem_im.2 ⟨i, h⟩)
  · exact hj (ht h)

theorem mem_update {t : Fin p → V} {v : V} {i j : Fin p} (hij : i ≠ j) :
    t i ∈ im (Function.update t j v) := mem_im_update.2 (Or.inr ⟨i, hij, rfl⟩)

/-- A vertex dropped from the current facet does not occur later. -/
theorem dropped {t : Fin p → V} (ht : Function.Injective t) {v v' : V} {k : Fin p}
    {L : List (Fin p × V)} (hf : Fresh t v ((k, v') :: L)) :
    ∀ s ∈ D (Function.update t k v) v' L, t k ∉ s := by
  intro s hs hk
  rcases D_sub L _ _ s hs _ hk with h | h
  · exact not_mem_update ht hf.head k h
  · refine hf.2 (t k) ?_ (mem_im.2 ⟨k, rfl⟩)
    simp only [verts, List.map_cons, List.mem_cons] at h ⊢
    exact Or.inr h

theorem opp_unique (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V), Function.Injective t →
    Fresh t v L → ∀ j, ∀ s ∈ D t v L, (∀ i, i ≠ j → t i ∈ s) → opp t v L j ∈ s := by
  induction L with
  | nil =>
    intro t v ht hf j s hs hsub
    simp only [D, mem_image, mem_univ, true_and] at hs
    obtain ⟨l, rfl⟩ := hs
    exact mem_im_update.2 (Or.inl rfl)
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v ht hf j s hs hsub
    rw [D, mem_union] at hs
    rw [opp]
    rcases hs with hs | hs
    · simp only [mem_image, mem_erase, mem_univ, and_true] at hs
      obtain ⟨l, hl, rfl⟩ := hs
      have hlj : l = j := by
        by_contra hne
        exact not_mem_update ht hf.head l (hsub l hne)
      rw [if_neg (by rw [← hlj]; exact hl)]
      exact mem_im_update.2 (Or.inl rfl)
    · have hjk : j = k := by
        by_contra hne
        exact dropped ht hf s hs (hsub k (Ne.symm hne))
      rw [if_pos hjk]
      refine ih _ _ (update_inj ht hf.head) hf.tail k s hs ?_
      intro i hi
      rw [Function.update_of_ne hi]
      exact hsub i (by rw [hjk]; exact hi)

theorem opp_exists (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V), ∀ j, ∃ s ∈ D t v L,
    (∀ i, i ≠ j → t i ∈ s) ∧ ∀ x ∈ s, x = opp t v L j ∨ ∃ i, i ≠ j ∧ t i = x := by
  induction L with
  | nil =>
    intro t v j
    refine ⟨im (Function.update t j v), ?_, fun i hi => mem_update hi, fun x hx => ?_⟩
    · simp only [D, mem_image, mem_univ, true_and]
      exact ⟨j, rfl⟩
    · exact mem_im_update.1 hx
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v j
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨s, hs, h1, h2⟩ := ih (Function.update t j v) v' j
      refine ⟨s, by rw [D, mem_union]; exact Or.inr hs, ?_, ?_⟩
      · intro i hi
        have := h1 i hi
        rwa [Function.update_of_ne hi] at this
      · intro x hx
        rcases h2 x hx with h | ⟨i, hi, h⟩
        · left
          rw [opp, if_pos rfl]
          exact h
        · right
          exact ⟨i, hi, by rwa [Function.update_of_ne hi] at h⟩
    · refine ⟨im (Function.update t j v), ?_, fun i hi => mem_update hi, fun x hx => ?_⟩
      · rw [D, mem_union]
        left
        simp only [mem_image, mem_erase, mem_univ, and_true]
        exact ⟨j, hjk, rfl⟩
      · rw [opp, if_neg hjk]
        exact mem_im_update.1 hx

theorem opp_eq {L L' : List (Fin p × V)} {t : Fin p → V} {v v' : V} (ht : Function.Injective t)
    (hf : Fresh t v L) (hf' : Fresh t v' L') (h : D t v L = D t v' L') (j : Fin p) :
    opp t v L j = opp t v' L' j := by
  obtain ⟨s, hs, h1, h2⟩ := opp_exists L t v j
  rw [h] at hs
  have hm := opp_unique L' t v' ht hf' j s hs h1
  rcases h2 _ hm with h3 | ⟨i, -, h3⟩
  · exact h3.symm
  · exact absurd (mem_im.2 ⟨i, h3⟩) (hf'.2 _ (opp_mem L' t v' j))

theorem D_inj (hp : 3 ≤ p) (L : List (Fin p × V)) : ∀ (L' : List (Fin p × V)) (t : Fin p → V)
    (v v' : V), L.length = L'.length → Function.Injective t → Fresh t v L → Fresh t v' L' →
    D t v L = D t v' L' → v = v' ∧ L = L' := by
  induction L with
  | nil =>
    intro L' t v v' hl ht hf hf' h
    have hL' : L' = [] := List.length_eq_zero_iff.1 hl.symm
    subst hL'
    have := opp_eq ht hf hf' h ⟨0, by omega⟩
    exact ⟨this, rfl⟩
  | cons q L ih =>
    obtain ⟨k, u⟩ := q
    intro L' t v v' hl ht hf hf' h
    obtain _ | ⟨⟨k', u'⟩, L'⟩ := L'
    · simp at hl
    have ho := opp_eq ht hf hf' h
    have hne : opp (Function.update t k v) u L k ≠ v := by
      intro he
      exact hf.ne (he ▸ opp_mem L _ u k)
    have hne' : opp (Function.update t k' v') u' L' k' ≠ v' := by
      intro he
      exact hf'.ne (he ▸ opp_mem L' _ u' k')
    have hthird : ∃ j : Fin p, j ≠ k ∧ j ≠ k' := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset (Fin p)) ⊆ {k, k'} := by
        intro j _
        by_cases hj : j = k
        · simp [hj]
        · simp [hcon j hj]
      have h1 := card_le_card hsub
      have h2 := card_le_two (a := k) (b := k')
      rw [card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨j, hj, hj'⟩ := hthird
    have hvv : v = v' := by
      have := ho j
      rwa [opp, opp, if_neg hj, if_neg hj'] at this
    subst hvv
    have hkk : k = k' := by
      by_contra hkk
      have := ho k
      rw [opp, opp, if_pos rfl, if_neg hkk] at this
      exact hne this
    subst hkk
    have hfil : ∀ (w : V) (M : List (Fin p × V)), Fresh t v ((k, w) :: M) →
        D (Function.update t k v) w M = (D t v ((k, w) :: M)).filter fun s => t k ∉ s := by
      intro w M hfM
      ext s
      rw [mem_filter, D, mem_union]
      constructor
      · intro hs
        exact ⟨Or.inr hs, dropped ht hfM s hs⟩
      · rintro ⟨hs | hs, hk⟩
        · simp only [mem_image, mem_erase, mem_univ, and_true] at hs
          obtain ⟨l, hl, rfl⟩ := hs
          exact absurd (mem_update (Ne.symm hl)) hk
        · exact hs
    have hD : D (Function.update t k v) u L = D (Function.update t k v) u' L' := by
      rw [hfil u L hf, hfil u' L' hf', h]
    obtain ⟨h1, h2⟩ := ih L' _ u u' (by simpa using hl) (update_inj ht hf.head) hf.tail hf'.tail hD
    refine ⟨rfl, ?_⟩
    rw [h1, h2]

theorem D_card_le (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V),
    (D t v L).card ≤ (p - 1) * L.length + p := by
  induction L with
  | nil =>
    intro t v
    simp only [D]
    refine card_image_le.trans ?_
    simp
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v
    rw [D]
    refine (card_union_le _ _).trans ?_
    have h1 : ((univ.erase k).image fun j => im (Function.update t j v)).card ≤ p - 1 := by
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have h2 := ih (Function.update t k v) v'
    rw [List.length_cons, Nat.mul_succ]
    omega

theorem D_cover (hp : 2 ≤ p) (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V),
    ∀ x ∈ verts v L, ∃ s ∈ D t v L, x ∈ s := by
  induction L with
  | nil =>
    intro t v x hx
    simp only [verts, List.map_nil, List.mem_singleton] at hx
    subst hx
    refine ⟨im (Function.update t ⟨0, by omega⟩ x), ?_, mem_im_update.2 (Or.inl rfl)⟩
    simp only [D, mem_image, mem_univ, true_and]
    exact ⟨_, rfl⟩
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v x hx
    have hx' : x = v ∨ x ∈ verts v' L := by
      simpa only [verts, List.map_cons, List.mem_cons] using hx
    rcases hx' with rfl | hx'
    · obtain ⟨j, hj⟩ : ∃ j : Fin p, j ≠ k := by
        haveI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp
        exact exists_ne k
      refine ⟨im (Function.update t j x), ?_, mem_im_update.2 (Or.inl rfl)⟩
      rw [D, mem_union]
      left
      simp only [mem_image, mem_erase, mem_univ, and_true]
      exact ⟨j, hj, rfl⟩
    · obtain ⟨s, hs, hxs⟩ := ih (Function.update t k v) v' x hx'
      exact ⟨s, by rw [D, mem_union]; exact Or.inr hs, hxs⟩

end OMA.K463360

open Finset OMA.S_mo_463360

namespace OMA.K463360

variable {n p : ℕ}

theorem D_nil_mem {V : Type} [DecidableEq V] {t : Fin p → V} {v : V} {s : Finset V} :
    s ∈ D t v [] ↔ ∃ j, im (Function.update t j v) = s := by
  simp only [D, mem_image, mem_univ, true_and]

/-- The least value of `y` on the tuple `t`. -/
noncomputable def mu [NeZero p] (t : Fin p → Fin n) (y : Fin n → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => y (t i)

theorem mu_le [NeZero p] (t : Fin p → Fin n) (y : Fin n → ℝ) (i : Fin p) : mu t y ≤ y (t i) :=
  inf'_le (fun i => y (t i)) (mem_univ i)

theorem mu_att [NeZero p] (t : Fin p → Fin n) (y : Fin n → ℝ) : ∃ i, y (t i) = mu t y := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin p)) (fun i => y (t i))
  exact ⟨i, hi.symm⟩

theorem mu_eq [NeZero p] {t : Fin p → Fin n} {y : Fin n → ℝ} {c : ℝ} (h1 : ∀ i, c ≤ y (t i))
    (h2 : ∃ i, y (t i) = c) : mu t y = c := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := h2
    rw [← hi]
    exact mu_le t y i
  · obtain ⟨i, hi⟩ := mu_att t y
    rw [← hi]
    exact h1 i

theorem mu_continuous [NeZero p] (t : Fin p → Fin n) : Continuous (mu t) := by
  unfold mu
  exact Continuous.finset_inf'_apply _ fun i _ => continuous_apply (t i)

noncomputable def stk (t : Fin p → Fin n) (v : Fin n) (x : Fin n → ℝ) : Fin n → ℝ := fun w =>
  x w - (if w = v then x v else 0) + (if w ∈ im t then x v / p else 0)

noncomputable def ustk [NeZero p] (t : Fin p → Fin n) (v : Fin n) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun w => y w + (if w = v then p * mu t y else 0) - (if w ∈ im t then mu t y else 0)

theorem stk_continuous (t : Fin p → Fin n) (v : Fin n) : Continuous (stk t v) := by
  refine continuous_pi fun w => ?_
  unfold stk
  split_ifs <;> fun_prop

theorem ustk_continuous [NeZero p] (t : Fin p → Fin n) (v : Fin n) : Continuous (ustk t v) := by
  refine continuous_pi fun w => ?_
  unfold ustk
  have := mu_continuous t
  split_ifs <;> fun_prop

theorem sum_ind (F : Finset (Fin n)) (c : ℝ) : ∑ w, (if w ∈ F then c else 0) = F.card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  congr 1
  ext x
  simp

section
variable [NeZero p] {t : Fin p → Fin n} (ht : Function.Injective t) {v : Fin n} (hv : v ∉ im t)
  {S : Finset (Finset (Fin n))} (hS : ∀ s ∈ S, v ∉ s) (hS' : ∀ s ∈ S, ¬ im t ⊆ s)

omit [NeZero p] in
include ht hv hS hS' in
theorem real_cases {x : Fin n → ℝ} (hx : x ∈ realization (S ∪ D t v [])) :
    (∃ i, x (t i) = 0) ∧ ((x v = 0 ∧ ∃ s ∈ S, ∀ w, x w ≠ 0 → w ∈ s) ∨
      ∀ w, x w ≠ 0 → w = v ∨ w ∈ im t) := by
  obtain ⟨-, s, hs, hsupp⟩ := hx
  rw [mem_union] at hs
  rcases hs with hs | hs
  · refine ⟨?_, Or.inl ⟨?_, s, hs, hsupp⟩⟩
    · obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 (hS' s hs)
      obtain ⟨i, rfl⟩ := mem_im.1 hw
      exact ⟨i, by_contra fun h => hws (hsupp _ h)⟩
    · exact by_contra fun h => hS s hs (hsupp _ h)
  · obtain ⟨j, rfl⟩ := D_nil_mem.1 hs
    refine ⟨⟨j, by_contra fun h => not_mem_update ht hv j (hsupp _ h)⟩, Or.inr fun w hw => ?_⟩
    rcases mem_im_update.1 (hsupp w hw) with h | ⟨i, -, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_im.2 ⟨i, h⟩)

omit [NeZero p] in
include hv in
theorem t_ne (i : Fin p) : t i ≠ v := fun h => hv (mem_im.2 ⟨i, h⟩)

omit [NeZero p] in
include hv in
theorem stk_t (x : Fin n → ℝ) (i : Fin p) : stk t v x (t i) = x (t i) + x v / p := by
  unfold stk
  rw [if_neg (t_ne hv i), if_pos (mem_im.2 ⟨i, rfl⟩), sub_zero]

omit [NeZero p] in
include hv in
theorem stk_v (x : Fin n → ℝ) : stk t v x v = 0 := by
  unfold stk
  rw [if_pos rfl, if_neg hv]
  ring

include ht hv hS hS' in
theorem stk_mem {x : Fin n → ℝ} (hx : x ∈ realization (S ∪ D t v [])) :
    stk t v x ∈ realization (S ∪ {im t}) := by
  have hc := (real_cases ht hv hS hS' hx).2
  obtain ⟨⟨h0, h1⟩, -⟩ := hx
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  refine ⟨⟨fun w => ?_, ?_⟩, ?_⟩
  · by_cases hw : w = v
    · rw [hw, stk_v hv]
    · unfold stk
      rw [if_neg hw, sub_zero]
      have h2 : (0 : ℝ) ≤ if w ∈ im t then x v / p else 0 := by
        split_ifs
        · exact div_nonneg (h0 v) (Nat.cast_nonneg p)
        · exact le_rfl
      exact add_nonneg (h0 w) h2
  · unfold stk
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind, im_card ht, h1]
    rw [Finset.sum_ite_eq' univ v (fun _ => x v), if_pos (mem_univ v)]
    field_simp
    ring
  · rcases hc with ⟨hxv, s, hs, hsupp⟩ | hsupp
    · refine ⟨s, mem_union_left _ hs, fun w hw => hsupp w ?_⟩
      unfold stk at hw
      simpa [hxv] using hw
    · refine ⟨im t, mem_union_right _ (mem_singleton_self _), fun w hw => ?_⟩
      by_contra hwt
      by_cases hwv : w = v
      · rw [hwv, stk_v hv] at hw
        exact hw rfl
      · unfold stk at hw
        rw [if_neg hwv, if_neg hwt, sub_zero, add_zero] at hw
        rcases hsupp w hw with h | h
        · exact hwv h
        · exact hwt h

include ht hv hS hS' in
theorem mu_stk {x : Fin n → ℝ} (hx : x ∈ realization (S ∪ D t v [])) :
    mu t (stk t v x) = x v / p := by
  obtain ⟨i, hi⟩ := (real_cases ht hv hS hS' hx).1
  refine mu_eq (fun j => ?_) ⟨i, ?_⟩
  · rw [stk_t hv]
    have := hx.1.1 (t j)
    linarith
  · rw [stk_t hv, hi, zero_add]

include ht hv hS hS' in
theorem ustk_stk {x : Fin n → ℝ} (hx : x ∈ realization (S ∪ D t v [])) :
    ustk t v (stk t v x) = x := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  funext w
  unfold ustk
  rw [mu_stk ht hv hS hS' hx]
  unfold stk
  have : (p : ℝ) * (x v / p) = x v := by field_simp
  rw [this]
  ring

include hv hS in
theorem zero_v {y : Fin n → ℝ} (hy : y ∈ realization (S ∪ {im t})) : y v = 0 := by
  obtain ⟨-, s, hs, hsupp⟩ := hy
  by_contra h
  have hvs := hsupp v h
  rw [mem_union, mem_singleton] at hs
  rcases hs with hs | rfl
  · exact hS s hs hvs
  · exact hv hvs

include hv in
theorem ustk_t (y : Fin n → ℝ) (i : Fin p) : ustk t v y (t i) = y (t i) - mu t y := by
  unfold ustk
  rw [if_neg (t_ne hv i), if_pos (mem_im.2 ⟨i, rfl⟩), add_zero]

include hv hS in
theorem ustk_v {y : Fin n → ℝ} (hy : y ∈ realization (S ∪ {im t})) :
    ustk t v y v = p * mu t y := by
  unfold ustk
  rw [if_pos rfl, if_neg hv, zero_v hv hS hy]
  ring

include hv hS in
theorem stk_ustk {y : Fin n → ℝ} (hy : y ∈ realization (S ∪ {im t})) :
    stk t v (ustk t v y) = y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  funext w
  unfold stk
  rw [ustk_v hv hS hy]
  unfold ustk
  have : (p : ℝ) * mu t y / p = mu t y := by field_simp
  rw [this]
  ring

include ht hv hS hS' in
theorem ustk_mem {y : Fin n → ℝ} (hy : y ∈ realization (S ∪ {im t})) :
    ustk t v y ∈ realization (S ∪ D t v []) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hyv := zero_v hv hS hy
  have hyv' := ustk_v hv hS hy
  obtain ⟨⟨h0, h1⟩, s, hs, hsupp⟩ := hy
  have hmu0 : 0 ≤ mu t y := by
    obtain ⟨i, hi⟩ := mu_att t y
    rw [← hi]
    exact h0 _
  refine ⟨⟨fun w => ?_, ?_⟩, ?_⟩
  · by_cases hw : w = v
    · rw [hw, hyv']
      exact mul_nonneg (Nat.cast_nonneg p) hmu0
    · by_cases hwt : w ∈ im t
      · obtain ⟨i, rfl⟩ := mem_im.1 hwt
        rw [ustk_t hv]
        have := mu_le t y i
        linarith
      · unfold ustk
        rw [if_neg hw, if_neg hwt, add_zero, sub_zero]
        exact h0 w
  · unfold ustk
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ind, im_card ht, h1]
    rw [Finset.sum_ite_eq' univ v (fun _ => (p : ℝ) * mu t y), if_pos (mem_univ v)]
    ring
  · rw [mem_union, mem_singleton] at hs
    rcases hs with hs | rfl
    · refine ⟨s, mem_union_left _ hs, fun w hw => hsupp w ?_⟩
      have hm : mu t y = 0 := by
        obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 (hS' s hs)
        obtain ⟨i, rfl⟩ := mem_im.1 hw
        exact mu_eq (fun j => h0 _) ⟨i, by_contra fun h => hws (hsupp _ h)⟩
      unfold ustk at hw
      simpa [hm] using hw
    · obtain ⟨j, hj⟩ := mu_att t y
      refine ⟨im (Function.update t j v), mem_union_right _ (D_nil_mem.2 ⟨j, rfl⟩), fun w hw => ?_⟩
      by_cases hwv : w = v
      · exact mem_im_update.2 (Or.inl hwv)
      · have hwt : w ∈ im t := by
          by_contra hwt
          unfold ustk at hw
          rw [if_neg hwv, if_neg hwt, add_zero, sub_zero] at hw
          exact hwt (hsupp w hw)
        obtain ⟨i, rfl⟩ := mem_im.1 hwt
        refine mem_update fun hij => hw ?_
        rw [ustk_t hv, hij, hj, sub_self]

include ht hv hS hS' in
theorem stack_homeo : Nonempty (realization (S ∪ D t v []) ≃ₜ realization (S ∪ {im t})) :=
  ⟨{ toFun := fun x => ⟨stk t v x.1, stk_mem ht hv hS hS' x.2⟩
     invFun := fun y => ⟨ustk t v y.1, ustk_mem ht hv hS hS' y.2⟩
     left_inv := fun x => Subtype.ext (ustk_stk ht hv hS hS' x.2)
     right_inv := fun y => Subtype.ext (stk_ustk hv hS y.2)
     continuous_toFun := by
       exact Continuous.subtype_mk ((stk_continuous t v).comp continuous_subtype_val) _
     continuous_invFun := by
       exact Continuous.subtype_mk ((ustk_continuous t v).comp continuous_subtype_val) _ }⟩

end

/-- Iterated stacking. -/
theorem tower_homeo [NeZero p] (L : List (Fin p × Fin n)) : ∀ (t : Fin p → Fin n) (v : Fin n)
    (S : Finset (Finset (Fin n))), Function.Injective t → Fresh t v L →
    (∀ s ∈ S, s.card = p) → im t ∉ S → (∀ s ∈ S, ∀ x ∈ verts v L, x ∉ s) →
    Nonempty (realization (S ∪ D t v L) ≃ₜ realization (S ∪ {im t})) := by
  have key : ∀ (t : Fin p → Fin n) (S : Finset (Finset (Fin n))), Function.Injective t →
      (∀ s ∈ S, s.card = p) → im t ∉ S → ∀ s ∈ S, ¬ im t ⊆ s := by
    intro t S ht hc hn s hs hsub
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hc s hs, im_card ht])
    exact hn (this ▸ hs)
  induction L with
  | nil =>
    intro t v S ht hf hc hn hS
    exact stack_homeo ht hf.head (fun s hs => hS s hs v (by simp [verts])) (key t S ht hc hn)
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v S ht hf hc hn hS
    have hvS : ∀ s ∈ S, v ∉ s := fun s hs => hS s hs v (by simp [verts])
    obtain ⟨e1⟩ := stack_homeo ht hf.head hvS (key t S ht hc hn)
    set A := (univ.erase k).image fun j => im (Function.update t j v) with hA
    have hAm : ∀ s ∈ A, ∃ j, j ≠ k ∧ im (Function.update t j v) = s := by
      intro s hs
      simpa only [hA, mem_image, mem_erase, mem_univ, and_true] using hs
    obtain ⟨e2⟩ := ih (Function.update t k v) v' (S ∪ A) (update_inj ht hf.head) hf.tail
      (by
        intro s hs
        rcases mem_union.1 hs with hs | hs
        · exact hc s hs
        · obtain ⟨j, -, rfl⟩ := hAm s hs
          exact im_card (update_inj ht hf.head))
      (by
        intro hs
        rcases mem_union.1 hs with hs | hs
        · exact hvS _ hs (mem_im_update.2 (Or.inl rfl))
        · obtain ⟨j, hj, h⟩ := hAm _ hs
          have h1 : t k ∈ im (Function.update t j v) := mem_update (Ne.symm hj)
          rw [h] at h1
          exact not_mem_update ht hf.head k h1)
      (by
        intro s hs x hx
        have hx' : x ∈ verts v ((k, v') :: L) := by
          simp only [verts, List.map_cons, List.mem_cons] at hx ⊢
          exact Or.inr hx
        rcases mem_union.1 hs with hs | hs
        · exact hS s hs x hx'
        · obtain ⟨j, -, rfl⟩ := hAm s hs
          intro hxs
          rcases mem_im_update.1 hxs with rfl | ⟨i, -, rfl⟩
          · exact hf.ne hx
          · exact hf.2 _ hx' (mem_im.2 ⟨i, rfl⟩))
    have h1 : S ∪ D t v ((k, v') :: L) = S ∪ A ∪ D (Function.update t k v) v' L := by
      rw [D, union_assoc]
    have h2 : S ∪ A ∪ {im (Function.update t k v)} = S ∪ D t v [] := by
      rw [union_assoc]
      congr 1
      ext s
      rw [D_nil_mem, mem_union, mem_singleton]
      constructor
      · rintro (hs | rfl)
        · obtain ⟨j, -, h⟩ := hAm s hs
          exact ⟨j, h⟩
        · exact ⟨k, rfl⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j = k
        · right; rw [hj]
        · left
          simp only [hA, mem_image, mem_erase, mem_univ, and_true]
          exact ⟨j, hj, rfl⟩
    rw [h1]
    rw [h2] at e2
    exact ⟨e2.trans e1⟩

end OMA.K463360

open Finset OMA.S_mo_463360

namespace OMA.K463360

variable {n p : ℕ}

/-- Differences to the coordinate `v`. -/
noncomputable def gg (t : Fin p → Fin n) (v : Fin n) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i => x (t i) - x v

theorem gg_apply (t : Fin p → Fin n) (v : Fin n) (x : Fin n → ℝ) (i : Fin p) :
    gg t v x i = x (t i) - x v := rfl

theorem gg_continuous (t : Fin p → Fin n) (v : Fin n) : Continuous (gg t v) := by
  unfold gg
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

/-- The minimum of zero and the coordinates. -/
noncomputable def nu [NeZero p] (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  min 0 (univ.inf' univ_nonempty fun i => z i)

theorem nu_continuous [NeZero p] : Continuous (nu : EuclideanSpace ℝ (Fin p) → ℝ) := by
  unfold nu
  refine continuous_const.min (Continuous.finset_inf'_apply _ fun i _ => ?_)
  fun_prop

theorem nu_le_zero [NeZero p] (z : EuclideanSpace ℝ (Fin p)) : nu z ≤ 0 := min_le_left _ _

theorem nu_le [NeZero p] (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) : nu z ≤ z i :=
  (min_le_right _ _).trans (inf'_le (fun i => z i) (mem_univ i))

theorem nu_att [NeZero p] (z : EuclideanSpace ℝ (Fin p)) : nu z = 0 ∨ ∃ i, z i = nu z := by
  unfold nu
  rcases min_choice (0 : ℝ) (univ.inf' univ_nonempty fun i => z i) with h | h
  · exact Or.inl h
  · right
    rw [h]
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin p)) (fun i => z i)
    exact ⟨i, hi.symm⟩

theorem nu_eq [NeZero p] {z : EuclideanSpace ℝ (Fin p)} {c : ℝ} (h0 : c ≤ 0) (h1 : ∀ i, c ≤ z i)
    (h2 : c = 0 ∨ ∃ i, z i = c) : nu z = c := by
  apply le_antisymm
  · rcases h2 with rfl | ⟨i, rfl⟩
    · exact nu_le_zero z
    · exact nu_le z i
  · rcases nu_att z with h | ⟨i, hi⟩
    · rw [h]; exact h0
    · rw [← hi]; exact h1 i

noncomputable def sg [NeZero p] (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i, (z i - nu z) + (- nu z)

theorem sg_continuous [NeZero p] : Continuous (sg : EuclideanSpace ℝ (Fin p) → ℝ) := by
  unfold sg
  have := nu_continuous (p := p)
  fun_prop

theorem sg_pos [NeZero p] {z : EuclideanSpace ℝ (Fin p)} (hz : z ≠ 0) : 0 < sg z := by
  have h1 : ∀ i ∈ (univ : Finset (Fin p)), 0 ≤ z i - nu z := fun i _ => by
    have := nu_le z i
    linarith
  have h2 := nu_le_zero z
  have h3 : 0 ≤ ∑ i, (z i - nu z) := sum_nonneg h1
  unfold sg
  rcases h2.lt_or_eq with h | h
  · linarith
  · rcases h3.lt_or_eq with h4 | h4
    · linarith
    · exfalso
      apply hz
      have h5 := (sum_eq_zero_iff_of_nonneg h1).1 h4.symm
      ext i
      have h6 := h5 i (mem_univ i)
      rw [h, sub_zero] at h6
      exact h6

noncomputable def hh [NeZero p] (t : Fin p → Fin n) (v : Fin n) (z : EuclideanSpace ℝ (Fin p)) :
    Fin n → ℝ := fun w =>
  (∑ i, (if t i = w then z i - nu z else 0) + (if v = w then - nu z else 0)) / sg z

section
variable [NeZero p] {t : Fin p → Fin n} (ht : Function.Injective t) {v : Fin n} (hv : v ∉ im t)

include ht hv in
theorem hh_t (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    hh t v z (t i) = (z i - nu z) / sg z := by
  unfold hh
  rw [if_neg (Ne.symm (t_ne hv i)), add_zero]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg fun h => hj (ht h)]
  · intro h
    exact absurd (mem_univ i) h

include hv in
theorem hh_v (z : EuclideanSpace ℝ (Fin p)) : hh t v z v = - nu z / sg z := by
  unfold hh
  rw [if_pos rfl, Finset.sum_eq_zero, zero_add]
  intro i _
  rw [if_neg (t_ne hv i)]

theorem hh_off (z : EuclideanSpace ℝ (Fin p)) {w : Fin n} (hw : w ∉ im t) (hwv : w ≠ v) :
    hh t v z w = 0 := by
  unfold hh
  rw [if_neg (Ne.symm hwv), Finset.sum_eq_zero, zero_add, zero_div]
  intro i _
  rw [if_neg fun h => hw (mem_im.2 ⟨i, h⟩)]

theorem hh_sum {z : EuclideanSpace ℝ (Fin p)} (hz : z ≠ 0) : ∑ w, hh t v z w = 1 := by
  unfold hh
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  rw [div_eq_one_iff_eq (sg_pos hz).ne']
  rfl

omit [NeZero p] in
include ht hv in
theorem base_cases {x : Fin n → ℝ} (hx : x ∈ realization ({im t} ∪ D t v [])) :
    (x v = 0 ∨ ∃ i, x (t i) = 0) ∧ (∑ i, x (t i) + x v = 1) := by
  obtain ⟨⟨h0, h1⟩, s, hs, hsupp⟩ := hx
  have hsub : s ⊆ insert v (im t) := by
    rw [mem_union, mem_singleton] at hs
    rcases hs with rfl | hs
    · exact subset_insert _ _
    · obtain ⟨j, rfl⟩ := D_nil_mem.1 hs
      intro w hw
      rcases mem_im_update.1 hw with rfl | ⟨i, -, rfl⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_im.2 ⟨i, rfl⟩)
  constructor
  · rw [mem_union, mem_singleton] at hs
    rcases hs with rfl | hs
    · exact Or.inl (by_contra fun h => hv (hsupp v h))
    · obtain ⟨j, rfl⟩ := D_nil_mem.1 hs
      exact Or.inr ⟨j, by_contra fun h => not_mem_update ht hv j (hsupp _ h)⟩
  · have h2 : ∑ w ∈ insert v (im t), x w = ∑ w, x w := by
      refine Finset.sum_subset (subset_univ _) fun w _ hw => ?_
      by_contra h
      exact hw (hsub (hsupp w h))
    rw [Finset.sum_insert hv, h1] at h2
    have h3 : ∑ w ∈ im t, x w = ∑ i, x (t i) := by
      rw [im, Finset.sum_image fun a _ b _ hab => ht hab]
    rw [h3] at h2
    linarith

omit [NeZero p] in
include ht hv in
theorem gg_ne {x : Fin n → ℝ} (hx : x ∈ realization ({im t} ∪ D t v [])) : gg t v x ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := base_cases ht hv hx
  have h3 : ∀ i, x (t i) = x v := by
    intro i
    have := congrArg (fun z : EuclideanSpace ℝ (Fin p) => z i) h
    simp only [gg_apply] at this
    have h4 : x (t i) - x v = 0 := this
    linarith
  have h4 : x v = 0 := by
    rcases h1 with h1 | ⟨i, hi⟩
    · exact h1
    · rw [← h3 i, hi]
  rw [Finset.sum_eq_zero fun i _ => by rw [h3 i, h4], h4] at h2
  norm_num at h2

include ht hv in
theorem hh_mem {z : EuclideanSpace ℝ (Fin p)} (hz : z ≠ 0) :
    hh t v z ∈ realization ({im t} ∪ D t v []) := by
  have hs := sg_pos hz
  refine ⟨⟨fun w => ?_, hh_sum hz⟩, ?_⟩
  · by_cases hw : w ∈ im t
    · obtain ⟨i, rfl⟩ := mem_im.1 hw
      rw [hh_t ht hv]
      exact div_nonneg (sub_nonneg.2 (nu_le z i)) hs.le
    · by_cases hwv : w = v
      · rw [hwv, hh_v hv]
        exact div_nonneg (neg_nonneg.2 (nu_le_zero z)) hs.le
      · rw [hh_off z hw hwv]
  · rcases nu_att z with h | ⟨j, hj⟩
    · refine ⟨im t, mem_union_left _ (mem_singleton_self _), fun w hw => ?_⟩
      by_contra hwt
      by_cases hwv : w = v
      · rw [hwv, hh_v hv, h, neg_zero, zero_div] at hw
        exact hw rfl
      · exact hw (hh_off z hwt hwv)
    · refine ⟨im (Function.update t j v), mem_union_right _ (D_nil_mem.2 ⟨j, rfl⟩), fun w hw => ?_⟩
      by_cases hwv : w = v
      · exact mem_im_update.2 (Or.inl hwv)
      · have hwt : w ∈ im t := by_contra fun hwt => hw (hh_off z hwt hwv)
        obtain ⟨i, rfl⟩ := mem_im.1 hwt
        refine mem_update fun hij => hw ?_
        rw [hh_t ht hv, hij, hj, sub_self, zero_div]

include ht hv in
theorem hh_gg {x : Fin n → ℝ} (hx : x ∈ realization ({im t} ∪ D t v [])) {c : ℝ} (hc : 0 < c) :
    hh t v (c • gg t v x) = x := by
  obtain ⟨h1, h2⟩ := base_cases ht hv hx
  have h0 := hx.1.1
  have hz : ∀ i, (c • gg t v x) i = c * (x (t i) - x v) := fun i => rfl
  have hnu : nu (c • gg t v x) = - (c * x v) := by
    refine nu_eq ?_ (fun i => ?_) ?_
    · have := mul_nonneg hc.le (h0 v)
      linarith
    · rw [hz]
      have := mul_nonneg hc.le (h0 (t i))
      linarith
    · rcases h1 with h1 | ⟨i, hi⟩
      · left
        rw [h1]
        ring
      · right
        refine ⟨i, ?_⟩
        rw [hz, hi]
        ring
  have hsg : sg (c • gg t v x) = c := by
    unfold sg
    rw [hnu]
    have : ∀ i, (c • gg t v x) i - - (c * x v) = c * x (t i) := fun i => by
      rw [hz]
      ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]
    linear_combination c * h2
  funext w
  by_cases hw : w ∈ im t
  · obtain ⟨i, rfl⟩ := mem_im.1 hw
    rw [hh_t ht hv, hnu, hsg, hz]
    field_simp
    ring
  · by_cases hwv : w = v
    · rw [hwv, hh_v hv, hnu, hsg]
      field_simp
    · rw [hh_off _ hw hwv]
      obtain ⟨-, s, hs, hsupp⟩ := hx
      by_contra hne
      have hws := hsupp w (Ne.symm hne)
      rw [mem_union, mem_singleton] at hs
      rcases hs with rfl | hs
      · exact hw hws
      · obtain ⟨j, rfl⟩ := D_nil_mem.1 hs
        rcases mem_im_update.1 hws with h | ⟨i, -, h⟩
        · exact hwv h
        · exact hw (mem_im.2 ⟨i, h⟩)

include ht hv in
theorem gg_hh {z : EuclideanSpace ℝ (Fin p)} (hz : z ≠ 0) :
    gg t v (hh t v z) = (sg z)⁻¹ • z := by
  ext i
  rw [gg_apply, hh_t ht hv, hh_v hv]
  have : ((sg z)⁻¹ • z) i = (sg z)⁻¹ * z i := rfl
  rw [this]
  have := (sg_pos hz).ne'
  field_simp
  ring

theorem hh_continuousOn : ContinuousOn (hh t v) {z | z ≠ 0} := by
  unfold hh
  refine continuousOn_pi.2 fun w => ?_
  have h1 := nu_continuous (p := p)
  have h2 := sg_continuous (p := p)
  refine ContinuousOn.div ?_ h2.continuousOn fun z hz => (sg_pos hz).ne'
  apply Continuous.continuousOn
  refine Continuous.add (continuous_finset_sum _ fun i _ => ?_) ?_
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

include ht hv in
theorem base_homeo : Nonempty (realization ({im t} ∪ D t v []) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := by
  have hsph : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, z.1 ≠ 0 := by
    intro z h
    have h1 := z.2
    rw [h] at h1
    simp at h1
  refine ⟨{ toFun := fun x => ⟨‖gg t v x.1‖⁻¹ • gg t v x.1, ?_⟩
            invFun := fun z => ⟨hh t v z.1, hh_mem ht hv (hsph z)⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (gg_ne ht hv x.2))
  · intro x
    apply Subtype.ext
    exact hh_gg ht hv x.2 (inv_pos.2 (norm_pos_iff.2 (gg_ne ht hv x.2)))
  · intro z
    apply Subtype.ext
    have hz := hsph z
    have hs := sg_pos hz
    have hn : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    change ‖gg t v (hh t v z.1)‖⁻¹ • gg t v (hh t v z.1) = z.1
    rw [gg_hh ht hv hz, norm_smul, hn, mul_one, norm_inv, inv_inv, Real.norm_of_nonneg hs.le,
      smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : realization ({im t} ∪ D t v []) => gg t v x.1 :=
      (gg_continuous t v).comp continuous_subtype_val
    exact (h1.norm.inv₀ fun x => norm_ne_zero_iff.2 (gg_ne ht hv x.2)).smul h1
  · refine Continuous.subtype_mk ?_ _
    exact hh_continuousOn.comp_continuous continuous_subtype_val hsph

end

/-- The stacked sphere. -/
def sph (t : Fin p → Fin n) (v : Fin n) (L : List (Fin p × Fin n)) : Finset (Finset (Fin n)) :=
  {im t} ∪ D t v L

theorem D_meets {V : Type} [DecidableEq V] (L : List (Fin p × V)) : ∀ (t : Fin p → V) (v : V),
    ∀ s ∈ D t v L, ∃ x ∈ verts v L, x ∈ s := by
  induction L with
  | nil =>
    intro t v s hs
    obtain ⟨j, rfl⟩ := D_nil_mem.1 hs
    exact ⟨v, by simp [verts], mem_im_update.2 (Or.inl rfl)⟩
  | cons q L ih =>
    obtain ⟨k, v'⟩ := q
    intro t v s hs
    rw [D, mem_union] at hs
    rcases hs with hs | hs
    · simp only [mem_image] at hs
      obtain ⟨j, -, rfl⟩ := hs
      exact ⟨v, by simp [verts], mem_im_update.2 (Or.inl rfl)⟩
    · obtain ⟨x, hx, hxs⟩ := ih _ _ s hs
      refine ⟨x, ?_, hxs⟩
      simp only [verts, List.map_cons, List.mem_cons] at hx ⊢
      exact Or.inr hx

theorem im_not_mem_D {t : Fin p → Fin n} {v : Fin n} {L : List (Fin p × Fin n)}
    (hf : Fresh t v L) : im t ∉ D t v L := by
  intro h
  obtain ⟨x, hx, hxs⟩ := D_meets L t v _ h
  exact hf.2 x hx hxs

theorem sph_homeo [NeZero p] {t : Fin p → Fin n} (ht : Function.Injective t) {v : Fin n}
    {L : List (Fin p × Fin n)} (hf : Fresh t v L) :
    Nonempty (realization (sph t v L) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := by
  obtain ⟨e1⟩ := base_homeo ht hf.head
  obtain _ | ⟨⟨k, v'⟩, L⟩ := L
  · exact ⟨e1⟩
  set A := (univ.erase k).image fun j => im (Function.update t j v) with hA
  have hAm : ∀ s ∈ A, ∃ j, j ≠ k ∧ im (Function.update t j v) = s := by
    intro s hs
    simpa only [hA, mem_image, mem_erase, mem_univ, and_true] using hs
  obtain ⟨e2⟩ := tower_homeo L (Function.update t k v) v' ({im t} ∪ A) (update_inj ht hf.head)
    hf.tail
    (by
      intro s hs
      rcases mem_union.1 hs with hs | hs
      · rw [mem_singleton.1 hs]
        exact im_card ht
      · obtain ⟨j, -, rfl⟩ := hAm s hs
        exact im_card (update_inj ht hf.head))
    (by
      intro hs
      rcases mem_union.1 hs with hs | hs
      · have h := mem_singleton.1 hs
        refine hf.head ?_
        rw [← h]
        exact mem_im_update.2 (Or.inl rfl)
      · obtain ⟨j, hj, h⟩ := hAm _ hs
        have h1 : t k ∈ im (Function.update t j v) := mem_update (Ne.symm hj)
        rw [h] at h1
        exact not_mem_update ht hf.head k h1)
    (by
      intro s hs x hx
      have hx' : x ∈ verts v ((k, v') :: L) := by
        simp only [verts, List.map_cons, List.mem_cons] at hx ⊢
        exact Or.inr hx
      rcases mem_union.1 hs with hs | hs
      · rw [mem_singleton.1 hs]
        exact hf.2 x hx'
      · obtain ⟨j, -, rfl⟩ := hAm s hs
        intro hxs
        rcases mem_im_update.1 hxs with rfl | ⟨i, -, rfl⟩
        · exact hf.ne hx
        · exact hf.2 _ hx' (mem_im.2 ⟨i, rfl⟩))
  have h1 : sph t v ((k, v') :: L) = {im t} ∪ A ∪ D (Function.update t k v) v' L := by
    rw [sph, D, union_assoc]
  have h2 : {im t} ∪ A ∪ {im (Function.update t k v)} = {im t} ∪ D t v [] := by
    rw [union_assoc]
    congr 1
    ext s
    rw [D_nil_mem, mem_union, mem_singleton]
    constructor
    · rintro (hs | rfl)
      · obtain ⟨j, -, h⟩ := hAm s hs
        exact ⟨j, h⟩
      · exact ⟨k, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = k
      · right; rw [hj]
      · left
        simp only [hA, mem_image, mem_erase, mem_univ, and_true]
        exact ⟨j, hj, rfl⟩
  rw [h1]
  rw [h2] at e2
  exact ⟨e2.trans e1⟩

theorem sph_inj (hp : 3 ≤ p) {t : Fin p → Fin n} (ht : Function.Injective t) {v v' : Fin n}
    {L L' : List (Fin p × Fin n)} (hl : L.length = L'.length) (hf : Fresh t v L)
    (hf' : Fresh t v' L') (h : sph t v L = sph t v' L') : v = v' ∧ L = L' := by
  refine D_inj hp L L' t v v' hl ht hf hf' ?_
  have h1 : ∀ (w : Fin n) (M : List (Fin p × Fin n)), Fresh t w M →
      (sph t w M).erase (im t) = D t w M := by
    intro w M hM
    ext s
    rw [sph, mem_erase, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · intro hs
      exact ⟨fun h => im_not_mem_D hM (h ▸ hs), Or.inr hs⟩
  rw [← h1 v L hf, ← h1 v' L' hf', h]

theorem sph_card_le (t : Fin p → Fin n) (v : Fin n) (L : List (Fin p × Fin n)) :
    (sph t v L).card ≤ (p - 1) * L.length + p + 1 := by
  refine (card_union_le _ _).trans ?_
  have := D_card_le L t v
  rw [card_singleton]
  omega

end OMA.K463360

open Finset OMA.S_mo_463360

namespace OMA.K463360

def t0 (m : ℕ) : Fin 4 → Fin (m + 5) := fun i => ⟨i.1, by omega⟩

def vtx (m : ℕ) : Fin (m + 1) → Fin (m + 5) := fun j => ⟨j.1 + 4, by omega⟩

theorem t0_inj (m : ℕ) : Function.Injective (t0 m) := by
  intro a b h
  have := congrArg Fin.val h
  exact Fin.ext this

theorem vtx_inj (m : ℕ) : Function.Injective (vtx m) := by
  intro a b h
  have : a.1 + 4 = b.1 + 4 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem vtx_not_mem (m : ℕ) (j : Fin (m + 1)) : vtx m j ∉ im (t0 m) := by
  intro h
  obtain ⟨i, hi⟩ := mem_im.1 h
  have : i.1 = j.1 + 4 := congrArg Fin.val hi
  omega

/-- The stacking list coded by a permutation and choices. -/
def lst (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) : List (Fin 4 × Fin (m + 5)) :=
  List.ofFn fun i : Fin m => (q.2 i, vtx m (q.1 i.succ))

theorem verts_lst (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) :
    verts (vtx m (q.1 0)) (lst m q) = List.ofFn fun j : Fin (m + 1) => vtx m (q.1 j) := by
  rw [List.ofFn_succ, verts, lst, List.map_ofFn]
  rfl

theorem fresh_lst (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) :
    Fresh (t0 m) (vtx m (q.1 0)) (lst m q) := by
  unfold Fresh
  rw [verts_lst]
  constructor
  · rw [List.nodup_ofFn]
    exact (vtx_inj m).comp q.1.injective
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact vtx_not_mem m _

def code (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) :
    Finset (Finset (Fin (m + 5))) := sph (t0 m) (vtx m (q.1 0)) (lst m q)

theorem code_inj (m : ℕ) : Function.Injective (code m) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := sph_inj (by norm_num) (t0_inj m) (by simp [lst]) (fresh_lst m q)
    (fresh_lst m q') h
  have h3 := List.ofFn_injective h2
  have h4 : ∀ i, (q.2 i, vtx m (q.1 i.succ)) = (q'.2 i, vtx m (q'.1 i.succ)) := fun i =>
    congrFun h3 i
  apply Prod.ext
  · apply Equiv.ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact vtx_inj m h1
    · exact vtx_inj m (Prod.ext_iff.1 (h4 i)).2
  · funext i
    exact (Prod.ext_iff.1 (h4 i)).1

theorem code_sphere (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) :
    IsSimplicialSphere 3 (code m q) := by
  have hf := fresh_lst m q
  refine ⟨?_, ?_, sph_homeo (t0_inj m) hf⟩
  · intro F hF
    rw [code, sph, mem_union, mem_singleton] at hF
    rcases hF with rfl | hF
    · exact im_card (t0_inj m)
    · exact D_card _ _ _ (t0_inj m) hf F hF
  · intro w
    by_cases hw : w.1 < 4
    · refine ⟨im (t0 m), ?_, mem_im.2 ⟨⟨w.1, hw⟩, rfl⟩⟩
      rw [code, sph, mem_union]
      exact Or.inl (mem_singleton_self _)
    · have hv : w ∈ verts (vtx m (q.1 0)) (lst m q) := by
        rw [verts_lst, List.mem_ofFn]
        refine ⟨q.1.symm ⟨w.1 - 4, by omega⟩, ?_⟩
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change w.1 - 4 + 4 = w.1
        omega
      obtain ⟨s, hs, hws⟩ := D_cover (by norm_num) (lst m q) (t0 m) _ w hv
      refine ⟨s, ?_, hws⟩
      rw [code, sph, mem_union]
      exact Or.inr hs

theorem code_card (m : ℕ) (q : Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) :
    (code m q).card < 3 * m + 6 := by
  have := sph_card_le (t0 m) (vtx m (q.1 0)) (lst m q)
  have hl : (lst m q).length = m := by simp [lst]
  rw [hl] at this
  unfold code
  omega

theorem count (m : ℕ) : (m + 1).factorial * 4 ^ m ≤ ∑ N : Fin (3 * m + 6), s 3 (m + 5) N := by
  have h1 : Nat.card (Equiv.Perm (Fin (m + 1)) × (Fin m → Fin 4)) =
      (m + 1).factorial * 4 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]
    simp
  have h2 : Nat.card (Σ N : Fin (3 * m + 6),
      {S : Finset (Finset (Fin (m + 5))) // IsSimplicialSphere 3 S ∧ S.card = N.1}) =
      ∑ N : Fin (3 * m + 6), s 3 (m + 5) N := by
    rw [Nat.card_sigma]
    rfl
  rw [← h1, ← h2]
  refine Nat.card_le_card_of_injective (fun q => ⟨⟨(code m q).card, code_card m q⟩,
    ⟨code m q, code_sphere m q, rfl⟩⟩) ?_
  intro q q' h
  apply code_inj m
  have h3 := congrArg (fun z : (Σ N : Fin (3 * m + 6),
      {S : Finset (Finset (Fin (m + 5))) // IsSimplicialSphere 3 S ∧ S.card = N.1}) => z.2.1) h
  exact h3

theorem key {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ n N : ℕ, (s 3 n N : ℝ) ≤ C * (n : ℝ) ^ ((N : ℝ) / ((3 : ℕ) : ℝ))) (m : ℕ) :
    (4 : ℝ) ^ (m + 5) ≤ 3072 * C * Real.exp 1 ^ (m + 5) * ((m : ℝ) + 5) ^ 2 := by
  set M : ℝ := (m : ℝ) + 5 with hM
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have hb : ∀ N : Fin (3 * m + 6), (s 3 (m + 5) N : ℝ) ≤ C * M ^ (m + 2) := by
    intro N
    refine (h (m + 5) N).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have hcast : ((m + 5 : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
    rw [hcast, ← Real.rpow_natCast M (m + 2)]
    refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
    have hN : N.1 ≤ 3 * m + 5 := by have := N.2; omega
    have hN' : (N.1 : ℝ) ≤ 3 * m + 5 := by exact_mod_cast hN
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h1 : ((m + 1).factorial : ℝ) * 4 ^ m ≤ (3 * m + 6) * (C * M ^ (m + 2)) := by
    have h2 : ((m + 1).factorial : ℝ) * 4 ^ m ≤ ∑ N : Fin (3 * m + 6), (s 3 (m + 5) N : ℝ) := by
      exact_mod_cast count m
    refine h2.trans ((Finset.sum_le_sum fun N _ => hb N).trans ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have h3 : M ^ (m + 5) ≤ Real.exp 1 ^ (m + 5) * (((m + 1).factorial : ℝ) * M ^ 4) := by
    have h4 := Real.pow_div_factorial_le_exp M hM0.le (m + 5)
    have h5 : Real.exp M = Real.exp 1 ^ (m + 5) := by
      rw [← Real.exp_nat_mul, hM]
      congr 1
      push_cast
      ring
    have h6 : (0 : ℝ) < ((m + 5).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ h6, h5] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h7 : ((m + 5).factorial : ℝ) =
        (m + 5) * ((m + 4) * ((m + 3) * ((m + 2) * ((m + 1).factorial : ℝ)))) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [h7]
    have h8 : (0 : ℝ) ≤ ((m + 1).factorial : ℝ) := by positivity
    have h9 : ((m : ℝ) + 5) * ((m + 4) * ((m + 3) * (m + 2))) ≤ M ^ 4 := by
      have e : M ^ 4 = M * (M * (M * M)) := by ring
      rw [e]
      gcongr <;> linarith
    calc ((m : ℝ) + 5) * ((m + 4) * ((m + 3) * ((m + 2) * ((m + 1).factorial : ℝ))))
        = ((m + 1).factorial : ℝ) * (((m : ℝ) + 5) * ((m + 4) * ((m + 3) * (m + 2)))) := by ring
      _ ≤ ((m + 1).factorial : ℝ) * M ^ 4 := mul_le_mul_of_nonneg_left h9 h8
  have hE : 0 < Real.exp 1 ^ (m + 5) := by positivity
  have h10 : 4 ^ m * M ^ (m + 5) ≤ (3 * C * Real.exp 1 ^ (m + 5) * M ^ 2) * M ^ (m + 5) := by
    calc 4 ^ m * M ^ (m + 5)
        ≤ 4 ^ m * (Real.exp 1 ^ (m + 5) * (((m + 1).factorial : ℝ) * M ^ 4)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Real.exp 1 ^ (m + 5) * M ^ 4 * (((m + 1).factorial : ℝ) * 4 ^ m) := by ring
      _ ≤ Real.exp 1 ^ (m + 5) * M ^ 4 * ((3 * m + 6) * (C * M ^ (m + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Real.exp 1 ^ (m + 5) * M ^ 4 * ((3 * M) * (C * M ^ (m + 2))) := by
          have : (3 * (m : ℝ) + 6) ≤ 3 * M := by rw [hM]; linarith
          gcongr
      _ = (3 * C * Real.exp 1 ^ (m + 5) * M ^ 2) * M ^ (m + 5) := by ring
  have h11 := le_of_mul_le_mul_right h10 (by positivity)
  calc (4 : ℝ) ^ (m + 5) = 1024 * 4 ^ m := by ring
    _ ≤ 1024 * (3 * C * Real.exp 1 ^ (m + 5) * M ^ 2) := by linarith
    _ = 3072 * C * Real.exp 1 ^ (m + 5) * M ^ 2 := by ring

theorem final : ¬ (type_of% @OMA.S_mo_463360.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 3 (by norm_num)
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hb : ∀ n N : ℕ, (s 3 n N : ℝ) ≤ C' * (n : ℝ) ^ ((N : ℝ) / ((3 : ℕ) : ℝ)) := by
    intro n N
    refine (hC n N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hk := key hC1 hb
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hr : 1 < 4 / Real.exp 1 := by
    rw [one_lt_div he]
    have := Real.exp_one_lt_d9
    linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hC0 : 0 < C' := by linarith
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (3072 * C') by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have h1 := hN (N + 5) (by omega)
  have h2 := hk N
  have hr0 : 0 < (4 / Real.exp 1) ^ (N + 5) := by positivity
  rw [div_lt_div_iff₀ hr0 (by positivity), div_pow] at h1
  have hE : 0 < Real.exp 1 ^ (N + 5) := by positivity
  rw [one_mul, lt_div_iff₀ hE] at h1
  push_cast at h1
  linarith

end OMA.K463360

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463360.main) := OMA.K463360.final
