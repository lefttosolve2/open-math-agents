import OMAStatements.S_mo_184328

/-!
Source: https://mathoverflow.net/questions/184328 (Jesko Hüttenhain).
Credit: @para1lel. The reverse search and the support descent are due to
@kieranhiett-maker, desk note #735222 and
https://github.com/kieranhiett-maker/open-math-agents/tree/b94dc2d8c8067f7b625a52a37e2c127f02930810/research/mo-184328.
-/

namespace OMA.R_mo_184328_R1

open OMA.S_mo_184328 Equiv Equiv.Perm Function

private def height {n d : ℕ} (s : PermTuple n d) : ℕ := ∑ i, (s i).support.card

private theorem height_le {n d : ℕ} (s : PermTuple n d) : height s ≤ d * n := by
  unfold height
  calc
    _ ≤ ∑ _i : Fin d, n := Finset.sum_le_sum fun i _ => by simpa using (s i).support.card_le_univ
    _ = d * n := by simp

private theorem height_conj {n d : ℕ} {s t : PermTuple n d} (h : SimConj s t) : height s = height t := by
  obtain ⟨p, hp⟩ := h
  unfold height
  exact Finset.sum_congr rfl fun i _ => by rw [hp i, card_support_conj]

private theorem height_zero {n d : ℕ} (s : PermTuple n d) : height s = 0 ↔ s = 1 := by
  constructor
  · intro h
    funext i
    have hi : (s i).support.card ≤ height s :=
      Finset.single_le_sum (f := fun j => (s j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp [h] at hi
    simpa using hi
  · rintro rfl
    simp [height]

private theorem conj_refl {n d : ℕ} (s : PermTuple n d) : SimConj s s := ⟨1, by simp⟩

private theorem conj_symm {n d : ℕ} {s t : PermTuple n d} (h : SimConj s t) : SimConj t s := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p⁻¹, fun i => by rw [hp i]; group⟩

private theorem conj_trans {n d : ℕ} {s t u : PermTuple n d}
    (hst : SimConj s t) (htu : SimConj t u) : SimConj s u := by
  obtain ⟨p, hp⟩ := hst
  obtain ⟨q, hq⟩ := htu
  exact ⟨q * p, fun i => by rw [hq i, hp i]; group⟩

private theorem descending_swap {α : Type} [Fintype α] [DecidableEq α]
    (p : Perm α) (x : α) (hx : p x ≠ x) :
    ((p * swap x (p x)).support).card < p.support.card := by
  have h₁ : x ∈ p.support := mem_support.mpr hx
  have h₂ : p x ∈ p.support := apply_mem_support.mpr h₁
  have sub : (p * swap x (p x)).support ⊆ p.support := by
    intro z hz
    by_contra h
    have hzx : z ≠ x := fun e => h (e ▸ h₁)
    have hzy : z ≠ p x := fun e => h (e ▸ h₂)
    have fixed : p z = z := by simpa [Perm.mem_support] using h
    exact (mem_support.mp hz) (by simp [mul_apply, swap_apply_of_ne_of_ne hzx hzy, fixed])
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨sub, fun e => ?_⟩
  have hm : p x ∈ (p * swap x (p x)).support := e.symm ▸ h₂
  exact (mem_support.mp hm) (by simp [mul_apply])

private def changeAt {n d : ℕ} (s : PermTuple n d) (i : Fin d) (a b : Fin n) : PermTuple n d :=
  Function.update s i (s i * Equiv.swap a b)

private theorem changeAt_twice {n d : ℕ} (s : PermTuple n d) (i : Fin d) (a b : Fin n) :
    changeAt (changeAt s i a b) i a b = s := by
  funext j
  by_cases h : j = i
  · subst j
    simp [changeAt, mul_assoc]
  · simp [changeAt, h]

private theorem changeAt_conj {n d : ℕ} (p : Equiv.Perm (Fin n)) {s t : PermTuple n d}
    (h : ∀ i, t i = p * s i * p⁻¹) (i : Fin d) (a b : Fin n) :
    ∀ j, changeAt t i (p a) (p b) j = p * changeAt s i a b j * p⁻¹ := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [changeAt, update_self, h i]
    have hswap : p * Equiv.swap a b * p⁻¹ = Equiv.swap (p a) (p b) := by
      exact Equiv.symm_trans_swap_trans a b p
    rw [← hswap]
    group
  · simp [changeAt, hj, h j]

private theorem height_changeAt_lt {n d : ℕ} (s : PermTuple n d) (i : Fin d) (x : Fin n)
    (hx : s i x ≠ x) : height (changeAt s i x (s i x)) < height s := by
  unfold height
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j
      simpa only [changeAt, update_self] using (descending_swap (s i) x hx).le
    · simp [changeAt, h]
  · exact ⟨i, Finset.mem_univ i, by simpa only [changeAt, update_self] using descending_swap (s i) x hx⟩

private def neighbors {n d : ℕ} (canonical : PermTuple n d → PermTuple n d)
    (s : PermTuple n d) : List (PermTuple n d) :=
  (List.finRange d).flatMap fun i => (List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b => canonical (changeAt s i a b)

private theorem mem_neighbors {n d : ℕ} (canonical : PermTuple n d → PermTuple n d)
    (s t : PermTuple n d) : t ∈ neighbors canonical s ↔ ∃ i a b, canonical (changeAt s i a b) = t := by
  simp [neighbors]

private theorem neighbors_symm {n d : ℕ} {canonical : PermTuple n d → PermTuple n d}
    (hc : ∀ s, SimConj s (canonical s)) (he : ∀ s t, SimConj s t → canonical s = canonical t)
    {s t : PermTuple n d} (hs : canonical s = s) (h : t ∈ neighbors canonical s) :
    s ∈ neighbors canonical t := by
  obtain ⟨i, a, b, ht⟩ := (mem_neighbors canonical s t).mp h
  obtain ⟨p, hp⟩ := hc (changeAt s i a b)
  rw [ht] at hp
  have hj := changeAt_conj p hp i a b
  rw [changeAt_twice] at hj
  exact (mem_neighbors canonical t s).mpr ⟨i, p a, p b, (he _ _ ⟨p, hj⟩).symm.trans hs⟩

private def parent {n d : ℕ} (canonical : PermTuple n d → PermTuple n d)
    (s : PermTuple n d) : PermTuple n d :=
  ((neighbors canonical s).find? fun t => decide (height t < height s)).getD 1

private theorem parent_spec {n d : ℕ} {canonical : PermTuple n d → PermTuple n d}
    (hc : ∀ s, SimConj s (canonical s)) {s : PermTuple n d} (h : s ≠ 1) :
    parent canonical s ∈ neighbors canonical s ∧ height (parent canonical s) < height s := by
  have he : ∃ i x, s i x ≠ x := by
    by_contra! H
    exact h (funext fun i => Equiv.ext (H i))
  obtain ⟨i, x, hx⟩ := he
  let t := canonical (changeAt s i x (s i x))
  have ht : t ∈ neighbors canonical s := (mem_neighbors canonical s t).mpr ⟨i, x, s i x, rfl⟩
  have hlt : height t < height s := by
    change height (canonical (changeAt s i x (s i x))) < height s
    rw [← height_conj (hc (changeAt s i x (s i x)))]
    exact height_changeAt_lt s i x hx
  unfold parent
  cases hf : (neighbors canonical s).find? (fun t => decide (height t < height s)) with
  | none =>
    have hn := List.find?_eq_none.mp hf t ht
    simp [hlt] at hn
  | some u =>
    have hdec := List.find?_some (p := fun t => decide (height t < height s)) hf
    exact ⟨List.mem_of_find?_eq_some hf, of_decide_eq_true hdec⟩

noncomputable section
open Classical in
private def children {n d : ℕ} (canonical : PermTuple n d → PermTuple n d)
    (s : PermTuple n d) : List (PermTuple n d) :=
  ((neighbors canonical s).filter fun t => decide (height s < height t ∧ parent canonical t = s)).dedup

private theorem children_spec {n d : ℕ} {canonical : PermTuple n d → PermTuple n d}
    (hc : ∀ s, SimConj s (canonical s)) (he : ∀ s t, SimConj s t → canonical s = canonical t)
    (s t : PermTuple n d) :
    t ∈ children canonical s ↔ canonical t = t ∧ parent canonical t = s ∧ height s < height t := by
  classical
  have idempotent (z : PermTuple n d) : canonical (canonical z) = canonical z :=
    (he z (canonical z) (hc z)).symm
  simp only [children, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hst, hp⟩
    obtain ⟨i, a, b, rfl⟩ := (mem_neighbors canonical s t).mp h
    exact ⟨idempotent _, hp, hst⟩
  · rintro ⟨ht, rfl, hst⟩
    have hn : t ≠ 1 := by
      rintro rfl
      simp [height] at hst
    exact ⟨neighbors_symm hc he ht (parent_spec hc hn).1, hst, rfl⟩

private theorem parent_monotone {n d : ℕ} {canonical : PermTuple n d → PermTuple n d}
    (hc : ∀ s, SimConj s (canonical s)) (s : PermTuple n d) :
    height (parent canonical s) ≤ height s := by
  by_cases hs : s = 1
  · subst s
    have hz := (height_zero (1 : PermTuple n d)).mpr rfl
    have hf : (neighbors canonical (1 : PermTuple n d)).find?
        (fun t => decide (height t < height (1 : PermTuple n d))) = none := by
      apply List.find?_eq_none.mpr
      simp [hz]
    simp [parent, hf]
  · exact (parent_spec hc hs).2.le

private theorem parent_normal {n d : ℕ} {canonical : PermTuple n d → PermTuple n d}
    (hc : ∀ s, SimConj s (canonical s)) (he : ∀ s t, SimConj s t → canonical s = canonical t)
    (s : PermTuple n d) : canonical (parent canonical s) = parent canonical s := by
  by_cases hs : s = 1
  · subst s
    have h₁ := (height_zero _).mp (Nat.eq_zero_of_le_zero
      ((height_zero (1 : PermTuple n d)).mpr rfl ▸ parent_monotone hc (1 : PermTuple n d)))
    have h₂ := (height_zero _).mp ((height_conj (hc (1 : PermTuple n d))).symm ▸
      (height_zero (1 : PermTuple n d)).mpr rfl)
    rw [h₁, h₂]
  · obtain ⟨i, a, b, hp⟩ := (mem_neighbors canonical s _).mp (parent_spec hc hs).1
    rw [← hp]
    exact (he _ _ (hc _)).symm

private def preorder {α : Type} (child : α → List α) : ℕ → α → List α
  | 0, a => [a]
  | k + 1, a => a :: (child a).flatMap (preorder child k)

private def Below {α : Type} (parent : α → α) (a b : α) : Prop := ∃ k, (parent^[k]) b = a

private theorem below_refl {α : Type} (p : α → α) (a : α) : Below p a a := ⟨0, rfl⟩

private theorem below_trans {α : Type} {p : α → α} {a b c : α}
    (hab : Below p a b) (hbc : Below p b c) : Below p a c := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

private theorem below_compare {α : Type} {p : α → α} {a b c : α}
    (ha : Below p a c) (hb : Below p b c) : Below p a b ∨ Below p b a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  rcases le_total j i with h | h
  · exact Or.inl ⟨i - j, by rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hi]⟩
  · exact Or.inr ⟨j - i, by rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]⟩

private theorem below_height {α : Type} {p : α → α} {rank : α → ℕ}
    (hle : ∀ x, rank (p x) ≤ rank x) {a b : α} (h : Below p a b) : rank a ≤ rank b := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hle _).trans ih

private theorem below_siblings {α : Type} {p : α → α} {rank : α → ℕ}
    (hle : ∀ x, rank (p x) ≤ rank x) {a b c z : α}
    (ha : p a = c) (hb : p b = c) (hca : rank c < rank a) (hcb : rank c < rank b)
    (haz : Below p a z) (hbz : Below p b z) : a = b := by
  rcases below_compare haz hbz with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero => exact hk.symm
    | succ k =>
      rw [Function.iterate_succ_apply, hb] at hk
      exact False.elim ((not_le_of_gt hca) (below_height hle ⟨k, hk⟩))
  · cases k with
    | zero => exact hk
    | succ k =>
      rw [Function.iterate_succ_apply, ha] at hk
      exact False.elim ((not_le_of_gt hcb) (below_height hle ⟨k, hk⟩))

private theorem preorder_below {α : Type} {p : α → α} {child : α → List α}
    (parent_of : ∀ a b, b ∈ child a → p b = a) {fuel : ℕ} {a b : α}
    (h : b ∈ preorder child fuel a) : Below p a b := by
  induction fuel generalizing a with
  | zero =>
    have : b = a := by simpa [preorder] using h
    subst a
    exact below_refl _ _
  | succ fuel ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact below_refl _ _
    · obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp h
      exact below_trans ⟨1, by simpa using parent_of a c hc⟩ (ih hcb)

private theorem preorder_nodup {α : Type} {p : α → α} {rank : α → ℕ} {child : α → List α}
    (hle : ∀ x, rank (p x) ≤ rank x)
    (edge : ∀ a b, b ∈ child a → p b = a ∧ rank a < rank b)
    (hd : ∀ a, (child a).Nodup) (fuel : ℕ) (a : α) : (preorder child fuel a).Nodup := by
  induction fuel generalizing a with
  | zero => simp [preorder]
  | succ fuel ih =>
    rw [preorder, List.nodup_cons, List.nodup_flatMap]
    constructor
    · intro h
      obtain ⟨c, hc, hca⟩ := List.mem_flatMap.mp h
      exact (not_le_of_gt (edge _ _ hc).2)
        (below_height hle (preorder_below (fun a b h => (edge a b h).1) hca))
    · refine ⟨fun c _ => ih c, ?_⟩
      apply (hd a).imp_of_mem
      intro b c hb hc hne z hzb hzc
      exact hne (below_siblings hle (edge _ _ hb).1 (edge _ _ hc).1 (edge _ _ hb).2 (edge _ _ hc).2
        (preorder_below (fun a b h => (edge a b h).1) hzb)
        (preorder_below (fun a b h => (edge a b h).1) hzc))

private theorem preorder_complete {α : Type} {p : α → α} {rank : α → ℕ} {child : α → List α}
    (include_child : ∀ a b, p b = a → rank a < rank b → b ∈ child a)
    {a b : α} {k fuel : ℕ} (h : (p^[k]) b = a) (hbound : k ≤ fuel)
    (strict : ∀ i < k, rank ((p^[i.succ]) b) < rank ((p^[i]) b)) : b ∈ preorder child fuel a := by
  induction k generalizing a fuel with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    subst a
    cases fuel <;> simp [preorder]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      let c := (p^[k]) b
      have hp : p c = a := by simpa [c, Function.iterate_succ_apply'] using h
      have hr : rank a < rank c := by simpa only [h, c] using strict k (Nat.lt_succ_self k)
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨c, include_child _ _ hp hr,
        ih rfl (Nat.le_of_succ_le_succ hbound) (fun i hi => strict i (by omega))⟩))

private theorem reaches_root {α : Type} {p : α → α} {rank : α → ℕ} {root : α}
    (lower : ∀ x, x ≠ root → rank (p x) < rank x) (x : α) :
    ∃ k ≤ rank x, (p^[k]) x = root ∧
      ∀ i < k, rank ((p^[i.succ]) x) < rank ((p^[i]) x) := by
  by_cases hx : x = root
  · exact ⟨0, Nat.zero_le _, hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  · obtain ⟨k, hk, hroot, hs⟩ := reaches_root lower (p x)
    refine ⟨k + 1, by have := lower x hx; omega, ?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using hroot
    · intro i hi
      cases i with
      | zero => simpa using lower x hx
      | succ i => simpa only [Function.iterate_succ_apply p _ x] using hs i (by omega)
termination_by rank x
decreasing_by exact lower x hx

private theorem canonical_preorder {n d : ℕ} (canonical : PermTuple n d → PermTuple n d)
    (hc : ∀ s, SimConj s (canonical s)) (he : ∀ s t, SimConj s t → canonical s = canonical t) :
    let reps := preorder (children canonical) (d * n) 1
    (∀ s, ∃ t ∈ reps, SimConj s t) ∧ reps.Pairwise (fun s t => ¬ SimConj s t) := by
  dsimp only
  let p := parent canonical
  let child := children canonical
  have childSpec (s t : PermTuple n d) (h : t ∈ child s) :
      p t = s ∧ height s < height t := by
    obtain ⟨_, hp, hh⟩ := (children_spec hc he s t).mp h
    exact ⟨hp, hh⟩
  have lower (x : PermTuple n d) (hx : x ≠ 1) : height (p x) < height x := (parent_spec hc hx).2
  have normRoot : canonical (1 : PermTuple n d) = 1 :=
    (height_zero _).mp ((height_conj (hc 1)).symm ▸ (height_zero (1 : PermTuple n d)).mpr rfl)
  have normal {fuel : ℕ} {a b : PermTuple n d} (ha : canonical a = a)
      (hb : b ∈ preorder child fuel a) : canonical b = b := by
    induction fuel generalizing a with
    | zero =>
      have : b = a := by simpa [preorder] using hb
      rwa [this]
    | succ fuel ih =>
      rcases List.mem_cons.mp hb with rfl | h
      · exact ha
      · obtain ⟨c, hc', hbc⟩ := List.mem_flatMap.mp h
        exact ih ((children_spec hc he _ _).mp hc').1 hbc
  constructor
  · intro s
    let t := canonical s
    have ht : canonical t = t := (he _ _ (hc s)).symm
    have hmem : t ∈ preorder child (d * n) 1 := by
      -- Only vertices on this chain are needed, so use the subtype of canonical tuples.
      let α := {x : PermTuple n d // canonical x = x}
      let q (x : α) : α := ⟨p x.val, parent_normal hc he _⟩
      let ch (x : α) : List α := (child x.val).attach.map fun y =>
        ⟨y.val, ((children_spec hc he _ _).mp y.property).1⟩
      have sublower (x : α) (hx : x ≠ ⟨1, normRoot⟩) : height (q x).val < height x.val :=
        lower x.val fun h => hx (Subtype.ext h)
      obtain ⟨j, hj, hq, hs'⟩ := reaches_root (rank := fun x : α => height x.val) sublower ⟨t, ht⟩
      have hincl (a b : α) (hp : q b = a) (hl : height a.val < height b.val) : b ∈ ch a := by
        have hm : b.val ∈ child a.val := (children_spec hc he _ _).mpr
          ⟨b.property, congrArg Subtype.val hp, hl⟩
        exact List.mem_map.mpr ⟨⟨b.val, hm⟩, List.mem_attach _ _, Subtype.ext rfl⟩
      have hm := preorder_complete hincl hq (hj.trans (height_le t)) hs'
      have lift_mem {fuel : ℕ} {a b : α} (h : b ∈ preorder ch fuel a) :
          b.val ∈ preorder child fuel a.val := by
        induction fuel generalizing a with
        | zero =>
          have : b = a := by simpa [preorder] using h
          simp [preorder, this]
        | succ fuel ih =>
          rcases List.mem_cons.mp h with rfl | hl
          · exact List.mem_cons_self
          · obtain ⟨c, hca, hbc⟩ := List.mem_flatMap.mp hl
            obtain ⟨z, _, rfl⟩ := List.mem_map.mp hca
            exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨z.val, z.property, ih hbc⟩))
      exact lift_mem hm
    exact ⟨t, hmem, hc s⟩
  · have hnodup := preorder_nodup (parent_monotone hc) childSpec
        (fun a => List.nodup_dedup _) (d * n) (1 : PermTuple n d)
    apply hnodup.imp_of_mem
    intro s t hs ht hne hst
    exact hne ((normal normRoot hs).symm.trans ((he _ _ hst).trans (normal normRoot ht)))

private def push {n d : ℕ} (child : PermTuple n d → List (PermTuple n d))
    (fuel : ℕ) (s : PermTuple n d) : List (ℕ × PermTuple n d) :=
  match fuel with
  | 0 => []
  | k + 1 => (child s).map (k, ·)

private theorem run_preorder {n d : ℕ} {M : Machine} {budget D : ℕ}
    {child : PermTuple n d → List (PermTuple n d)}
    {config : List (ℕ × PermTuple n d) → Config M}
    (emit : ∀ fuel ≤ D, ∀ s pending, ∃ ticks ≤ budget,
      run M ticks (config ((fuel, s) :: pending)) = some (config (push child fuel s ++ pending), record s))
    {fuel : ℕ} (hf : fuel ≤ D) (s : PermTuple n d) (pending : List (ℕ × PermTuple n d))
    (suffix : List (PermTuple n d)) (after : enumerates M budget suffix (config pending)) :
    enumerates M budget (preorder child fuel s ++ suffix) (config ((fuel, s) :: pending)) := by
  obtain ⟨ticks, htime, hrun⟩ := emit fuel hf s pending
  cases fuel with
  | zero => exact ⟨ticks, htime, _, hrun, after⟩
  | succ k =>
    refine ⟨ticks, htime, _, hrun, ?_⟩
    change enumerates M budget ((child s).flatMap (preorder child k) ++ suffix)
      (config (((child s).map (k, ·)) ++ pending))
    generalize child s = siblings
    induction siblings with
    | nil => exact after
    | cons c rest ih =>
      simpa only [List.flatMap_cons, List.map_cons, List.cons_append, List.append_assoc] using
        run_preorder emit (Nat.le_of_succ_le hf) c ((rest.map (k, ·)) ++ pending)
          (rest.flatMap (preorder child k) ++ suffix) ih
termination_by fuel

/-- A polynomial-time machine computing one canonical tuple in the orbit of its input. -/
def H1 : Prop :=
  ∃ canonical : ∀ n d, PermTuple n d → PermTuple n d,
    (∀ n d s, SimConj s (canonical n d s)) ∧
    (∀ n d s t, SimConj s t → canonical n d s = canonical n d t) ∧
    ∃ (M : Machine) (C k : ℕ), ∀ n d (s : PermTuple n d),
      let tape : List (Fin 3) := List.replicate n (1 : Fin 3) ++ [(2 : Fin 3)] ++
        List.replicate d (1 : Fin 3) ++ [(2 : Fin 3)] ++
        (record s).map (fun x : Out => (match x with | .bit false => 1 | .bit true => 2 | .delimiter => 0 : Fin 3))
      let start : Config M := ⟨0, fun i => Turing.Tape.mk₁ (if i = 0 then tape else [])⟩
      ∃ ticks ≤ C * (n + d + 1) ^ k, ∃ last,
        run M ticks start = some (last, record (canonical n d s)) ∧ step M last = none

/-- A local worklist machine operation: pop and print a tuple, form its children
using canonicalization and swaps, and push them with the depth decremented. -/
def H2 : Prop :=
  ∀ canonical : ∀ n d, PermTuple n d → PermTuple n d,
    (∃ (M : Machine) (C k : ℕ), ∀ n d (s : PermTuple n d),
      let tape : List (Fin 3) := List.replicate n (1 : Fin 3) ++ [(2 : Fin 3)] ++
        List.replicate d (1 : Fin 3) ++ [(2 : Fin 3)] ++
        (record s).map (fun x : Out => (match x with | .bit false => 1 | .bit true => 2 | .delimiter => 0 : Fin 3))
      let start : Config M := ⟨0, fun i => Turing.Tape.mk₁ (if i = 0 then tape else [])⟩
      ∃ ticks ≤ C * (n + d + 1) ^ k, ∃ last,
        run M ticks start = some (last, record (canonical n d s)) ∧ step M last = none) →
    ∃ (M : Machine) (C k : ℕ), ∀ n d,
      let rank (s : PermTuple n d) : ℕ := ∑ j, (s j).support.card
      let near (s : PermTuple n d) : List (PermTuple n d) :=
        (List.finRange d).flatMap fun i => (List.finRange n).flatMap fun a =>
          (List.finRange n).map fun b => canonical n d (Function.update s i (s i * Equiv.swap a b))
      let up (s : PermTuple n d) := ((near s).find? fun t => decide (rank t < rank s)).getD 1
      let down (s : PermTuple n d) :=
        ((near s).filter fun t => decide (rank s < rank t ∧ up t = s)).dedup
      ∃ state : List (ℕ × PermTuple n d) → Config M,
        state [(d * n, 1)] = initial M n d ∧ step M (state []) = none ∧
        ∀ fuel ≤ d * n, ∀ s : PermTuple n d, ∀ pending,
          let tasks := match fuel with | 0 => [] | j + 1 => (down s).map (j, ·)
          ∃ ticks ≤ C * (n + d + 1) ^ k,
            run M ticks (state ((fuel, s) :: pending)) = some (state (tasks ++ pending), record s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_184328.main := by
  rintro ⟨canonical, hc, he, fast⟩ localStep
  obtain ⟨M, C, k, hs⟩ := localStep canonical fast
  refine ⟨M, C, k, fun n d => ?_⟩
  let child := children (canonical n d)
  obtain ⟨cfg, hinit, hhalt, hemit⟩ := hs n d
  obtain ⟨cover, unique⟩ := canonical_preorder (canonical n d) (hc n d) (he n d)
  refine ⟨preorder child (d * n) 1, cover, unique, ?_⟩
  have ended : @enumerates M (C * (n + d + 1) ^ k) n d [] (cfg []) :=
    ⟨0, Nat.zero_le _, cfg [], rfl, hhalt⟩
  simpa only [List.append_nil, hinit] using
    run_preorder (child := child) (config := cfg) hemit (Nat.le_refl (d * n)) 1 [] [] ended


end

end OMA.R_mo_184328_R1
