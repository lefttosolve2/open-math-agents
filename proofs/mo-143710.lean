import OMAStatements.S_mo_143710
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.GroupWithZero.Basic

open OMA.S_mo_143710 Finset
open scoped Classical
namespace CoreTrees

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable {F I H E : Finset (V × V)} {e : V × V} {r : V} {t : Fin k → V}

lemma subflat {b : V → Bool} (h : F ⊆ H) (hb : Flat H b) :
    Flat F b := fun a ha => hb a (h ha)

lemma flat_add {b : V → Bool} (h : Flat F b) (he : b e.1 = b e.2) :
    Flat (insert e F) b := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact he
  · exact h a ha

lemma link_mono {x y : V} (h : F ⊆ H) (hl : Linked F x y) :
    Linked H x y := fun b hb => hl b (subflat h hb)

lemma join_mono (h : F ⊆ H) (hj : Joined F r t) :
    Joined H r t := fun i => link_mono h (hj i)

lemma conn_join (h : Connected H) : Joined H r t := fun i => h r (t i)

-- Color flips are used both to extend independent edges and to remove a bridge.
def flip (b c : V → Bool) (x : V) : Bool := xor (b x) (c x)

lemma flat_flip {b c : V → Bool} (hb : Flat F b) (hc : Flat F c) :
    Flat F (flip b c) := by
  intro a ha
  simp only [flip, hb a ha, hc a ha]

lemma xor_diff (a b c d : Bool) (h : a ≠ b) (g : c ≠ d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Prescribe an arbitrary root color and edge differences on the current forest.
def Free (r : V) (I : Finset (V × V)) : Prop :=
  ∀ (z : Bool) (d : V × V → Bool), ∃ b : V → Bool,
    b r = z ∧ ∀ a ∈ I, xor (b a.1) (b a.2) = d a

lemma extend (h : Free r I) (he : ¬ Linked I e.1 e.2) : Free r (insert e I) := by
  intro z d
  obtain ⟨b, hr, hb⟩ := h z d
  by_cases ha : xor (b e.1) (b e.2) = d e
  · exact ⟨b, hr, fun a hmem => by
      rcases mem_insert.mp hmem with rfl | hm
      · exact ha
      · exact hb a hm⟩
  unfold Linked at he
  push Not at he
  obtain ⟨u, hu, hj⟩ := he
  let c := fun x => xor (u x) (u r)
  have hc : Flat I c := by intro a hm; simp only [c, hu a hm]
  have hce : c e.1 ≠ c e.2 := by
    simp [c, hj]
  refine ⟨flip b c, by simp [flip,c,hr], ?_⟩
  intro a hm
  rcases mem_insert.mp hm with rfl | hm
  · unfold flip
    revert ha hce
    generalize b a.1 = p, b a.2 = q, c a.1 = s, c a.2 = w, d a = v
    cases p <;> cases q <;> cases s <;> cases w <;> cases v <;> decide
  · rw [← hb a hm]
    simp only [flip, hc a hm]
    generalize b a.1 = p, b a.2 = q, c a.2 = s
    cases p <;> cases q <;> cases s <;> decide


lemma size_leaf (hi : Free r I) (hc : Connected I) :
    Fintype.card V = I.card + 1 := by
  let f : (V → Bool) → Bool × (I → Bool) := fun b =>
    (b r, fun a => xor (b a.val.1) (b a.val.2))
  have inj : Function.Injective f := by
    intro b c h
    have hroot : b r = c r := congrArg Prod.fst h
    have hflat : Flat I (flip b c) := by
      intro a ha
      have hx : xor (b a.1) (b a.2) = xor (c a.1) (c a.2) :=
        congrFun (congrArg Prod.snd h) (⟨a,ha⟩ : I)
      unfold flip
      revert hx
      generalize b a.1 = p, b a.2 = q, c a.1 = s, c a.2 = w
      cases p <;> cases q <;> cases s <;> cases w <;> decide
    funext x
    have hx := hc x r _ hflat
    simpa [flip, hroot] using hx
  have sur : Function.Surjective f := by
    rintro ⟨z, d⟩
    obtain ⟨b, hb, hd⟩ := hi z (fun a => if h : a ∈ I then d ⟨a,h⟩ else false)
    exact ⟨b, Prod.ext hb (funext fun a => by simpa [f,a.property] using hd a.val a.property)⟩
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_coe] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) (by dsimp only; rw [h, pow_succ, mul_comm])

lemma bridge (hc : Connected (insert e H)) (hd : ¬ Connected H)
    (ht : Joined H r t) (hs : F ⊆ H) (hj : Joined (insert e F) r t) :
    Joined F r t := by
  unfold Connected Linked at hd
  push Not at hd
  obtain ⟨x,y,u,hu,hxy⟩ := hd
  have jump : u e.1 ≠ u e.2 := fun h => hxy (hc x y u (flat_add hu h))
  intro i b hb
  by_cases he : b e.1 = b e.2
  · exact hj i b (flat_add hb he)
  have hx := hj i (flip b u)
    (flat_add (flat_flip hb (subflat hs hu)) (xor_diff _ _ _ _ he jump))
  simpa [flip, ht i u hu] using hx


def sign (F : Finset (V × V)) : ℤ := (-1 : ℤ) ^ (Fintype.card V + 1 + F.card)

lemma sign_step (he : e ∉ F) : sign (insert e F) = -sign F := by
  simp [sign, card_insert_of_notMem he, ← Nat.add_assoc, pow_succ]

noncomputable def term (r : V) (t : Fin k → V) (F : Finset (V × V)) : ℤ :=
  if Joined F r t then sign F else 0

-- Split the alternating sum into the delete and retain branches.
lemma decision (r : V) (t : Fin k → V) (L : List (V × V)) (I : Finset (V × V))
    (hn : L.Nodup) (hs : Disjoint I L.toFinset) (hi : Free r I)
    (hc : Connected (I ∪ L.toFinset)) :
    (∑ U ∈ L.toFinset.powerset, term r t (I ∪ U)) = (paths r t I L : ℤ) := by
  induction L generalizing I with
  | nil =>
    simp only [List.toFinset_nil, union_empty] at hc
    have hsign : sign I = 1 := by
      unfold sign
      rw [size_leaf hi hc, show I.card + 1 + 1 + I.card = 2 * (I.card + 1) by omega,
        pow_mul, neg_one_sq, one_pow]
    simp [paths, term, conn_join (r := r) (t := t) hc, hsign]
  | cons e L ih =>
    obtain ⟨hnm, hn⟩ := List.nodup_cons.mp hn
    have hem : e ∉ L.toFinset := by simpa using hnm
    rw [List.toFinset_cons, disjoint_insert_right] at hs
    obtain ⟨hei, hs⟩ := hs
    rw [List.toFinset_cons, union_insert] at hc
    rw [List.toFinset_cons, sum_powerset_insert hem, paths]
    simp only [union_insert, ← insert_union]
    have cancel (ha : ∀ U ∈ L.toFinset.powerset,
        Joined (insert e I ∪ U) r t → Joined (I ∪ U) r t) :
        (∑ U ∈ L.toFinset.powerset, term r t (I ∪ U)) +
        (∑ U ∈ L.toFinset.powerset, term r t (insert e I ∪ U)) = 0 := by
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro U hu
      have hiff : Joined (insert e I ∪ U) r t ↔ Joined (I ∪ U) r t :=
        ⟨ha U hu, join_mono (union_subset_union (subset_insert _ _) (Subset.refl _))⟩
      have hne : e ∉ I ∪ U := fun h => (mem_union.mp h).elim hei
        (fun h => hem (mem_powerset.mp hu h))
      unfold term
      rw [hiff, insert_union, sign_step hne]
      split <;> simp
    split
    next hl =>
      rw [Nat.cast_zero]
      apply cancel
      intro U _ hj i b hb
      apply hj i b
      rw [insert_union]
      exact flat_add hb (hl b (subflat subset_union_left hb))
    next hl =>
      have hkeep := ih (insert e I) hn (disjoint_insert_left.mpr ⟨hem, hs⟩)
        (extend hi hl) (by rwa [insert_union])
      split
      next hd =>
        rw [ih I hn hs hi hd, hkeep, Nat.cast_add]
      next hd =>
        split
        next ht =>
          rw [Nat.cast_zero]
          apply cancel
          intro U hu hj
          rw [insert_union] at hj
          exact bridge hc hd ht (union_subset_union (Subset.refl _) (mem_powerset.mp hu)) hj
        next ht =>
          rw [hkeep]
          conv_rhs => rw [← zero_add (↑(paths r t (insert e I) L) : ℤ)]
          congr 1
          apply sum_eq_zero
          intro U hu
          exact if_neg fun hj => ht
            (join_mono (union_subset_union (Subset.refl _) (mem_powerset.mp hu)) hj)



lemma cmem {v : V} : v ∈ component F r ↔ Linked F r v := by simp [component]

lemma cmono (h : F ⊆ H) : component F r ⊆ component H r :=
  fun _ hv => cmem.mpr (link_mono h (cmem.mp hv))

-- Adding an edge outside the root component leaves that component unchanged.
lemma outside (ha : e.1 ∉ component F r) (hb : e.2 ∉ component F r) :
    component (insert e F) r = component F r := by
  refine Subset.antisymm ?_ (cmono (subset_insert _ _))
  let b := fun x => decide (x ∈ component F r)
  have hf : Flat F b := by
    intro a h
    have he : a.1 ∈ component F r ↔ a.2 ∈ component F r := by
      rw [cmem, cmem]
      exact ⟨fun u c hc => (u c hc).trans (hc a h),
             fun u c hc => (u c hc).trans (hc a h).symm⟩
    simp [b, he]
  have hr : r ∈ component F r := cmem.mpr fun _ _ => rfl
  intro v hv
  have hh := cmem.mp hv b (flat_add hf (by simp [b, ha, hb]))
  simpa [b, hr] using hh

noncomputable def pick (E : Finset (V × V)) (r : V) (U : Finset V) : V × V :=
  if h : ∃ e ∈ E, e.1 ∉ U ∧ e.2 ∉ U then Classical.choose h else (r,r)

lemma pick_spec {U : Finset V} (h : ¬ Covers E U) (r : V) :
    pick E r U ∈ E ∧ (pick E r U).1 ∉ U ∧ (pick E r U).2 ∉ U := by
  unfold Covers at h
  push Not at h
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

def toggle (e : V × V) (F : Finset (V × V)) :=
  if e ∈ F then F.erase e else insert e F

lemma toggle_out (ha : e.1 ∉ component F r) (hb : e.2 ∉ component F r) :
    component (toggle e F) r = component F r := by
  unfold toggle
  split
  next he =>
    have h := outside (F := F.erase e) (e := e) (r := r)
      (fun h => ha (cmono (erase_subset _ _) h)) (fun h => hb (cmono (erase_subset _ _) h))
    rw [insert_erase he] at h
    exact h.symm
  next => exact outside ha hb

lemma toggle_sign (F : Finset (V × V)) (e : V × V) : sign (toggle e F) = -sign F := by
  unfold toggle
  split
  next he =>
    have h := sign_step (notMem_erase e F)
    rw [insert_erase he] at h
    rw [h, neg_neg]
  next he => exact sign_step he


noncomputable def weight (k : ℕ) (r : V) (F : Finset (V × V)) : ℤ :=
  sign F * ((component F r).card : ℤ)^k

-- Pair up all the terms that fail to cover the ambient edges.
lemma discard (E : Finset (V × V)) (r : V) (k : ℕ) :
    (∑ F ∈ E.powerset with ¬ Covers E (component F r), weight k r F) = 0 := by
  let g := fun F => toggle (pick E r (component F r)) F
  have inv (F : Finset (V × V)) (h : ¬ Covers E (component F r)) :
      component (g F) r = component F r :=
    toggle_out (pick_spec h r).2.1 (pick_spec h r).2.2
  apply sum_involution (fun F _ => g F)
  · intro F hf
    unfold weight
    rw [inv F (mem_filter.mp hf).2]
    unfold g
    rw [toggle_sign, neg_mul, add_neg_cancel]
  · intro F _ _
    unfold g toggle
    generalize pick E r (component F r) = a
    split
    next h => exact fun heq => notMem_erase _ _ (heq.symm ▸ h)
    next h => exact fun heq => h (by rw [← heq]; exact mem_insert_self _ _)
  · intro F hf
    obtain ⟨hs,hc⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, by rwa [inv F hc]⟩
    unfold g toggle
    split
    · exact (erase_subset _ _).trans (mem_powerset.mp hs)
    · exact insert_subset (pick_spec hc r).1 (mem_powerset.mp hs)
  · intro F hf
    change g (g F) = F
    conv_lhs => unfold g
    rw [inv F (mem_filter.mp hf).2]
    generalize pick E r (component F r) = a
    by_cases h : a ∈ F <;> simp [toggle, h]

lemma rooted (E : Finset (V × V)) (r : V) (k : ℕ) :
    (∑ F ∈ E.powerset, if Covers E (component F r) then weight k r F else 0) =
      ∑ F ∈ E.powerset, weight k r F := by
  rw [← sum_filter, ← sum_filter_add_sum_filter_not E.powerset
    (fun F => Covers E (component F r)) (weight k r), discard, add_zero]


-- Each additional mark has as many choices as the root component has vertices.
lemma marks (k : ℕ) (r : V) (F : Finset (V × V)) :
    weight k r F = ∑ t : Fin k → V, term r t F := by
  let e : {t : Fin k → V // Joined F r t} ≃ (Fin k → component F r) :=
    { toFun := fun t i => ⟨t.val i, cmem.mpr (t.property i)⟩
      invFun := fun t => ⟨fun i => (t i).val, fun i => cmem.mp (t i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  unfold term weight
  rw [← sum_filter, sum_const, h, nsmul_eq_mul, Nat.cast_pow, mul_comm]

end CoreTrees
open CoreTrees

theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  intro V _ _ L hn hc k
  unfold elser
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro r _
  change (∑ F ∈ L.toFinset.powerset, if Covers L.toFinset (component F r) then weight k r F else 0) = _
  rw [rooted L.toFinset r k, Nat.cast_sum]
  simp_rw [marks]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hi : Free r ∅ := by
    intro z d
    exact ⟨fun _ => z, rfl, by simp⟩
  simpa using decision r t L ∅ hn (by simp) hi (by simpa using hc)

