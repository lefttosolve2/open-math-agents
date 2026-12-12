import OMAReductions.R_opg_switching_reconstruction_conjecture_R2_H2_R1

-- Reduction opg-switching-reconstruction-conjecture.R2.H2.R1.H2.R1 of step opg-switching-reconstruction-conjecture.R2.H2.R1.H2
-- Credit: @para1lel


/-!
# Switching reconstruction from two fixed vertices and odd orbit moments

Normalize at one of the two vertices fixed by all two-graph automorphisms.
A card match on either fixed vertex must exchange the two marks, unless the
original graphs are isomorphic. Outside the pair this changes every sign,
where a sign records adjacency to the first fixed vertex. Every other card
therefore identifies a one-sign flip with a one-sign flip of the negative
vector, preserving both the normalized graph and the class D of vertices
at which the two marks have equal adjacency. Both classes are nonempty:
otherwise swapping the marks preserves the two-graph.

Let M(Q) be the sum of the products on Q over all automorphisms preserving D.
Summing the matched card moments over the flipped coordinate shows that
(|X| - 2|Q|) M(Q) vanishes for odd |Q|. In particular each invariant class
has balanced signs. Expanding products over the positive half P detects the
absence of a sign reverser: all terms cancel except possibly the top term,
forcing |P| odd and 2 M(P) at least 2^|P| times the order of the sign
stabilizer. In particular the orbit of the coloring has at least 2^(|P|-1)
elements, regardless of how many permutations fix it.

The two remaining questions are entirely about a single graph with a marked
subset and a balanced sign vector. They ask for an odd moment below the
middle layer when the top moment reaches the indicated threshold. H1 is the
case of a two-element class (an invariant pair, with only one independent
sign). H2 treats two classes of size at least four.

The parity, alignment and switch cancellation lemmas below are adapted from
@pRizz's parent reduction (opg-switching-reconstruction-conjecture.R2.H2.R1).
Stanley, Reconstruction from vertex-switching (1985), uses the spectrum of
the switch operator. Here its sign characters are used on the residual set.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R1_H2_R1

open OMA.S_opg_switching_reconstruction_conjecture
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K : SimpleGraph X) (D : Finset X)
    (z : X → ℤ), (∀ x, z x = 1 ∨ z x = -1) →
    let P := univ.filter (fun x => z x = 1)
    let Γ := univ.filter (fun g : Equiv.Perm X =>
      (∀ x y, K.Adj (g x) (g y) ↔ K.Adj x y) ∧ ∀ x, g x ∈ D ↔ x ∈ D)
    let M := fun Q : Finset X => ∑ g ∈ Γ, ∏ x ∈ Q, z (g x)
    let W := Γ.filter (fun g => ∀ x, z (g x) = z x)
    Fintype.card X = 2 * P.card → Odd P.card → 3 ≤ P.card →
    (∑ x ∈ D, z x) = 0 → (D.card = 2 ∨ Fintype.card X = D.card + 2) →
    (∀ S : Finset X, (∀ g ∈ Γ, ∀ x, x ∈ S ↔ g x ∈ S) → (∑ x ∈ S, z x) = 0) →
    (2:ℤ)^P.card * W.card ≤ 2 * M P →
    ∃ Q : Finset X, Odd Q.card ∧ Q.card < P.card ∧ M Q ≠ 0

def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K : SimpleGraph X) (D : Finset X)
    (z : X → ℤ), (∀ x, z x = 1 ∨ z x = -1) →
    let P := univ.filter (fun x => z x = 1)
    let Γ := univ.filter (fun g : Equiv.Perm X =>
      (∀ x y, K.Adj (g x) (g y) ↔ K.Adj x y) ∧ ∀ x, g x ∈ D ↔ x ∈ D)
    let M := fun Q : Finset X => ∑ g ∈ Γ, ∏ x ∈ Q, z (g x)
    let W := Γ.filter (fun g => ∀ x, z (g x) = z x)
    Fintype.card X = 2 * P.card → Odd P.card → 3 ≤ P.card →
    (∑ x ∈ D, z x) = 0 → 4 ≤ D.card → D.card + 4 ≤ Fintype.card X →
    (∀ S : Finset X, (∀ g ∈ Γ, ∀ x, x ∈ S ↔ g x ∈ S) → (∑ x ∈ S, z x) = 0) →
    (2:ℤ)^P.card * W.card ≤ 2 * M P →
    ∃ Q : Finset X, Odd Q.card ∧ Q.card < P.card ∧ M Q ≠ 0


section Moments

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma toggle_sum (Q : Finset X) (u : X ≃ X) (z : X → ℤ) :
    (∑ a : X, ∏ x ∈ Q, if u x = a then -z (u x) else z (u x)) =
      ((Fintype.card X : ℤ) - 2 * Q.card) * ∏ x ∈ Q, z (u x) := by
  rw [← u.sum_comp (fun a => ∏ x ∈ Q, if u x = a then -z (u x) else z (u x))]
  let p := ∏ x ∈ Q, z (u x)
  calc
    _ = ∑ a : X, (p - (if a ∈ Q then 1 else 0) * (2*p)) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ Q
      · dsimp [p]
        rw [if_pos ha, ← mul_prod_erase _ _ ha, ← mul_prod_erase _ _ ha]
        simp only [↓reduceIte, u.injective.eq_iff]
        rw [prod_congr (s₂ := Q.erase a) (g := fun x => z (u x)) rfl
          (fun x hx => if_neg (mem_erase.mp hx).1)]
        ring
      · simp only [if_neg ha, zero_mul, sub_zero, p]
        refine prod_congr rfl fun x hx => ?_
        exact if_neg (show u x ≠ u a from fun h => ha (u.injective h ▸ hx))
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole]
      simp [p]
      ring

private lemma odd_moment (Γ : Finset (Equiv.Perm X)) (z : X → ℤ) (τ : X ≃ X)
    (cards : ∀ a : X, ∃ f : Equiv.Perm X,
      (∀ g, g ∈ Γ ↔ g.trans f ∈ Γ) ∧
      ∀ x, (if x = a then -z x else z x) = -(if f x = τ a then -z (f x) else z (f x)))
    (Q : Finset X) (ho : Odd Q.card) (hs : 2*Q.card ≠ Fintype.card X) :
    (∑ g ∈ Γ, ∏ x ∈ Q, z (g x)) = 0 := by
  let W := fun (a : X) (g : Equiv.Perm X) => ∏ x ∈ Q, if g x = a then -z (g x) else z (g x)
  have one (a : X) : (∑ g ∈ Γ, W a g) = -∑ g ∈ Γ, W (τ a) g := by
    obtain ⟨f, hf, hc⟩ := cards a
    rw [← sum_neg_distrib]
    refine sum_bij' (fun g _ => g.trans f) (fun g _ => g.trans f.symm)
      (fun g hg => (hf g).mp hg) (fun g hg => (hf _).mpr ?_) ?_ ?_ ?_
    · simpa [Equiv.trans_assoc] using hg
    · intros; simp [Equiv.trans_assoc]
    · intros; simp [Equiv.trans_assoc]
    · intro g _
      dsimp [W]
      simp_rw [hc, prod_neg, ho.neg_one_pow, neg_one_mul]
      rfl
  have key : (∑ a, ∑ g ∈ Γ, W a g) = 0 := by
    have eq := sum_congr (s₁ := univ) rfl (fun a _ => one a)
    rw [sum_neg_distrib, τ.sum_comp (fun a => ∑ g ∈ Γ, W a g)] at eq
    omega
  rw [sum_comm] at key
  dsimp [W] at key
  simp_rw [toggle_sum Q _ z] at key
  rw [← mul_sum] at key
  exact (mul_eq_zero.mp key).resolve_left (by omega)

omit [Fintype X] [DecidableEq X] in
private lemma balanced (Γ : Finset (Equiv.Perm X)) (hΓ : Γ.Nonempty) (z : X → ℤ)
    (hzero : ∀ x, (∑ g ∈ Γ, z (g x)) = 0)
    (S : Finset X) (hs : ∀ g ∈ Γ, ∀ x, x ∈ S ↔ g x ∈ S) :
    ∑ x ∈ S, z x = 0 := by
  have zero : (∑ x ∈ S, ∑ g ∈ Γ, z (g x)) = 0 := by simp [hzero]
  rw [sum_comm] at zero
  have e (g : Equiv.Perm X) (hg : g ∈ Γ) : (∑ x ∈ S, z (g x)) = ∑ x ∈ S, z x := by
    refine sum_bij' (fun x _ => g x) (fun x _ => g.symm x)
      (fun x hx => (hs g hg x).mp hx) (fun x hx => (hs g hg _).mpr (by simpa))
      (fun x _ => g.symm_apply_apply x) (fun x _ => g.apply_symm_apply x) (fun _ _ => rfl)
  rw [sum_eq_card_nsmul e, nsmul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast hΓ.card_pos.ne')

omit [Fintype X] [DecidableEq X] in
private lemma half_size (z : X → ℤ) (sign : ∀ x, z x = 1 ∨ z x = -1)
    (S : Finset X) (h : ∑ x ∈ S, z x = 0) :
    S.card = 2 * (S.filter fun x => z x = 1).card := by
  have eq : (∑ x ∈ S, z x) = ∑ x ∈ S, ((if z x = 1 then (1:ℤ) else 0)*2 - 1) := by
    refine sum_congr rfl fun x _ => ?_
    rcases sign x with a|a <;> simp [a]
  rw [sum_sub_distrib, ← sum_mul, sum_boole, h, sum_const, nsmul_eq_mul] at eq
  omega

/-- Only the term indexed by the whole positive set can distinguish the two colors. -/
private lemma top_moment (Γ : Finset (Equiv.Perm X)) (hid : Equiv.refl X ∈ Γ)
    (z : X → ℤ) (sign : ∀ x, z x = 1 ∨ z x = -1)
    (zero : ∀ Q : Finset X, Odd Q.card → 2 * Q.card ≠ Fintype.card X →
      (∑ g ∈ Γ, ∏ x ∈ Q, z (g x)) = 0)
    (P : Finset X) (hP : ∀ x, x ∈ P ↔ z x = 1) (hk : Fintype.card X = 2 * P.card)
    (nr : ∀ g ∈ Γ, ¬ ∀ x, z (g x) = -z x) :
    let W := Γ.filter (fun g => ∀ x, z (g x) = z x)
    Odd P.card ∧ (2:ℤ)^P.card * W.card ≤ 2 * (∑ g ∈ Γ, ∏ x ∈ P, z (g x)) := by
  intro W
  have wpos : 0 < W.card := card_pos.mpr ⟨Equiv.refl X, mem_filter.mpr ⟨hid, fun _ => rfl⟩⟩
  let M (Q : Finset X) := ∑ g ∈ Γ, ∏ x ∈ Q, z (g x)
  let plus (g : Equiv.Perm X) := ∏ x ∈ P, (1 + z (g x))
  let minus (g : Equiv.Perm X) := ∏ x ∈ P, (1 + -z (g x))
  have h0 (g : Equiv.Perm X) (hg : g ∈ Γ) : minus g = 0 := by
    have ex : ∃ x ∈ P, z (g x) = 1 := by
      by_contra! fail
      let N := univ \ P
      have hN (x : X) : x ∈ N ↔ z x = -1 := by
        simp [N, hP]; rcases sign x with h|h <;> simp [h]
      have cover : P.image g = N := by
        apply eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          exact (hN _).mpr ((sign _).resolve_left (fail x hx))
        · rw [card_image_of_injective _ g.injective]
          dsimp [N]
          rw [card_sdiff_of_subset (subset_univ _), card_univ]
          omega
      apply nr g hg
      intro x
      by_cases hx : x ∈ P
      · rw [(hP x).mp hx, (sign _).resolve_left (fail x hx)]
      · have hy : g x ∉ N := by simpa [← cover, g.injective.mem_finset_image] using hx
        rw [(sign _).resolve_right (mt (hN _).mpr hy), (sign x).resolve_left (mt (hP _).mpr hx)]
        norm_num
    obtain ⟨x,hx,eq⟩ := ex
    exact prod_eq_zero hx (by rw [eq]; norm_num)
  have lb : (2 : ℤ)^P.card * W.card ≤ (∑ g ∈ Γ, plus g) - ∑ g ∈ Γ, minus g := by
    rw [sum_eq_zero h0, sub_zero]
    have heq : (∑ g ∈ W, plus g) = (2 : ℤ)^P.card * W.card := by
      rw [sum_eq_card_nsmul (b := (2:ℤ)^P.card) (by
        intro g hg
        have stab := (mem_filter.mp hg).2
        rw [← prod_const]
        exact prod_congr rfl fun x hx => by simp [stab, (hP x).mp hx])]
      rw [nsmul_eq_mul, mul_comm]
    rw [← heq]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ => prod_nonneg fun x _ => ?_)
    rcases sign (g x) with a|a <;> omega
  have ep : (∑ g ∈ Γ, plus g) = ∑ Q ∈ P.powerset, M Q := by
    simp only [plus, prod_one_add, M]; rw [sum_comm]
  have em : (∑ g ∈ Γ, minus g) = ∑ Q ∈ P.powerset, (-1:ℤ)^Q.card * M Q := by
    simp only [minus, prod_one_add, prod_neg, M, mul_sum]; rw [sum_comm]
  rw [ep, em, ← sum_sub_distrib, sum_eq_single P] at lb
  · rcases Nat.even_or_odd P.card with he|ho
    · rw [he.neg_one_pow, one_mul, sub_self] at lb
      exact False.elim ((by positivity : (0:ℤ) < 2^P.card * W.card).not_ge lb)
    · rw [ho.neg_one_pow, neg_one_mul] at lb
      exact ⟨ho, by change (2:ℤ)^P.card * W.card ≤ 2 * M P; linarith⟩
  · intro Q hQ hne
    have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hQ, hne⟩)
    rcases Nat.even_or_odd Q.card with he|ho
    · rw [he.neg_one_pow, one_mul, sub_self]
    · have e : M Q = 0 := zero Q ho (by omega)
      rw [e, mul_zero, sub_zero]
  · simp

end Moments

-- Adapted from the parent reduction by @pRizz.
private theorem adjacency_switch {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r x y : V) :
    (switch G r).Adj x y ↔ x ≠ y ∧ (if x = r ∨ y = r then ¬ G.Adj x y else G.Adj x y) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : x = r ∨ y = r
  · have hr : y = r ∨ x = r := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (y = r ∨ x = r) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

private theorem parity_switch {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r x y z : V) :
    (((switch G r).Adj x y ↔ (switch G r).Adj x z) ↔ (switch G r).Adj y z) ↔
      ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) := by
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hxz : x = z
  · subst z
    simp [SimpleGraph.adj_comm]
  by_cases hyz : y = z
  · subst z
    simp
  by_cases hx : x = r <;> by_cases hy : y = r <;> by_cases hz : z = r <;>
    simp_all [adjacency_switch] <;> tauto

private theorem parity_of_card_iso {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v w : V}
    (e : switch G v ≃g switch H w) (x y z : V) :
    ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((H.Adj (e.toEquiv x) (e.toEquiv y) ↔ H.Adj (e.toEquiv x) (e.toEquiv z)) ↔
        H.Adj (e.toEquiv y) (e.toEquiv z)) := by
  calc
    _ ↔ (((switch G v).Adj x y ↔ (switch G v).Adj x z) ↔ (switch G v).Adj y z) :=
      (parity_switch G v x y z).symm
    _ ↔ (((switch H w).Adj (e x) (e y) ↔ (switch H w).Adj (e x) (e z)) ↔
        (switch H w).Adj (e y) (e z)) := by simp only [e.map_rel_iff]
    _ ↔ _ := parity_switch H w (e x) (e y) (e z)

private theorem agrees_on_fixed_vertex {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v w v' w' : V}
    (e₀ : switch G v ≃g switch H w) (e : switch G v' ≃g switch H w') (a : V)
    (hf : ∀ f : V ≃ V, (∀ x y z, ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a) :
    e a = e₀ a := by
  have he := hf (e.toEquiv.trans e₀.toEquiv.symm) (by
    intro x y z
    have h := parity_of_card_iso e₀
      (e₀.toEquiv.symm (e.toEquiv x)) (e₀.toEquiv.symm (e.toEquiv y))
      (e₀.toEquiv.symm (e.toEquiv z))
    simp only [Equiv.apply_symm_apply] at h
    simpa only [Equiv.trans_apply] using (parity_of_card_iso e x y z).trans h.symm)
  change e₀.toEquiv.symm (e a) = a at he
  exact e₀.toEquiv.symm_apply_eq.mp he

private theorem exists_away_from_pair {V : Type} [Fintype V] [DecidableEq V]
    (hn : 5 ≤ Fintype.card V) (p q r s : V) :
    ∃ x : V, x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ s := by
  let forbidden : Finset V := {p, q, r, s}
  have hcard : forbidden.card ≤ 4 := by
    calc
      forbidden.card ≤ ({q, r, s} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({r, s} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({s} : Finset V).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hex : ∃ x, x ∉ forbidden := by
    by_contra! hf
    have hs : Finset.univ ⊆ forbidden := fun a _ => hf a
    have ht := Finset.card_le_card hs
    rw [Finset.card_univ] at ht
    omega
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, by simpa [forbidden] using hx⟩

private theorem unswitch_iso {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {a b : V}
    (e : switch G a ≃g switch H b) (he : e a = b) : Nonempty (G ≃g H) := by
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change H.Adj (e x) (e y) ↔ G.Adj x y
  by_cases hxy : x = y
  · subst y
    simp
  have h := e.map_rel_iff (a := x) (b := y)
  by_cases hmark : x = a ∨ y = a <;>
    simp [adjacency_switch, ← he, e.injective.eq_iff, e.injective.ne_iff, hxy, hmark] at h <;>
    tauto


section FixedPair

variable {V : Type} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma match_pair (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ v : V, switch G v ≃g switch H (σ v))
    (hniso : ¬ Nonempty (G ≃g H)) {a b : V} (hab : a ≠ b)
    (ha : ∀ v, e v a = e a a) (hb : ∀ v, e v b = e a b) :
    σ a = e a b ∧ σ b = e a a := by
  have edge : H.Adj (e a a) (e a b) ↔ G.Adj a b := by
    obtain ⟨x, hxa, hxb, hxσa, hxσb⟩ :=
      exists_away_from_pair hn a b (σ.symm (e a a)) (σ.symm (e a b))
    have hsa : e a a ≠ σ x := fun h => hxσa (by simp [h])
    have hsb : e a b ≠ σ x := fun h => hxσb (by simp [h])
    have h := (e x).map_rel_iff (a := a) (b := b)
    rw [ha, hb] at h
    simpa [adjacency_switch, hxa.symm, hxb.symm, hsa, hsb, hab, (e a).injective.ne hab] using h
  have trigger (v : V) (hv : v = a ∨ v = b) : e a a = σ v ∨ e a b = σ v := by
    have h := (e v).map_rel_iff (a := a) (b := b)
    rw [ha, hb, adjacency_switch, adjacency_switch, if_pos (show a = v ∨ b = v from hv.imp Eq.symm Eq.symm)] at h
    by_contra hn'
    rw [if_neg hn', and_iff_right ((e a).injective.ne hab), and_iff_right hab, edge] at h
    tauto
  constructor
  · exact ((trigger a (.inl rfl)).resolve_left (fun h => hniso (unswitch_iso (e a) h))).symm
  · exact ((trigger b (.inr rfl)).resolve_right (fun h => hniso (unswitch_iso (e b) ((hb b).trans h)))).symm

omit [Fintype V] in
private lemma twice_flip {a b : V} (hab : a ≠ b) {σ : V ≃ V}
    (e : switch G a ≃g switch H (σ a)) (h : σ a = e b)
    {x : V} (ha : x ≠ a) (hb : x ≠ b) : H.Adj (e a) (e x) ↔ ¬ G.Adj a x := by
  have hn := e.map_rel_iff (a := a) (b := x)
  simpa [adjacency_switch, e.injective.ne ha.symm, ha.symm, show e a ≠ σ a from fun h1 => e.injective.ne hab (h1.trans h),
    show e x ≠ σ a from fun h1 => e.injective.ne hb (h1.trans h)] using hn

set_option maxHeartbeats 800000 in
omit [Fintype V] in
/-- If the two adjacency profiles agree or disagree everywhere off the pair,
exchanging the two vertices preserves triple parity. -/
private lemma split_classes (G : SimpleGraph V) {a b : V} (hab : a ≠ b)
    (ha : ∀ f : V ≃ V, (∀ x y z, ((G.Adj x y ↔ G.Adj x z) ↔ G.Adj y z) ↔
      ((G.Adj (f x) (f y) ↔ G.Adj (f x) (f z)) ↔ G.Adj (f y) (f z))) → f a = a)
    (d : Prop) : ∃ x : V, x ≠ a ∧ x ≠ b ∧ ((G.Adj a x ↔ G.Adj b x) ↔ d) := by
  by_contra! miss
  let f := Equiv.swap a b
  let U (x : V) : Prop := (x = a ∨ x = b) ∧ d
  have edge (x y : V) : G.Adj (f x) (f y) ↔ ((U x ↔ U y) ↔ G.Adj x y) := by
    have aux (x : V) (hx : x ≠ a) (hy : x ≠ b) : ((G.Adj a x ↔ G.Adj b x) ↔ ¬d) := by
      have m := miss x hx hy
      tauto
    by_cases xa : x = a
    · subst x
      by_cases ya : y = a
      · subst y; simp
      by_cases yb : y = b
      · subst y; simp [f, U, G.adj_comm]
      have q := aux y ya yb
      simp [f, U, ya, yb, Equiv.swap_apply_of_ne_of_ne]; tauto
    by_cases xb : x = b
    · subst x
      by_cases ya : y = a
      · subst y; simp [f, U, G.adj_comm]
      by_cases yb : y = b
      · subst y; simp
      have q := aux y ya yb
      simp [f, U, ya, yb, Equiv.swap_apply_of_ne_of_ne]; tauto
    have q := aux x xa xb
    by_cases ya : y = a
    · subst y
      rw [G.adj_comm (f x), G.adj_comm x]
      simp [f, U, xa, xb, Equiv.swap_apply_of_ne_of_ne]; tauto
    by_cases yb : y = b
    · subst y
      rw [G.adj_comm (f x), G.adj_comm x]
      simp [f, U, xa, xb, Equiv.swap_apply_of_ne_of_ne]; tauto
    simp [f, U, xa, xb, ya, yb, Equiv.swap_apply_of_ne_of_ne]
  apply hab.symm
  have fix := ha f (by intro x y z; rw [edge, edge, edge]; grind only)
  simpa [f] using fix

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem recover_iso {a b : V} (e : V ≃ V)
    (ab : H.Adj (e a) (e b) ↔ G.Adj a b)
    (edge : ∀ x, x ≠ a → x ≠ b → (H.Adj (e a) (e x) ↔ G.Adj a x))
    (par : ∀ x y, ((G.Adj a x ↔ G.Adj a y) ↔ G.Adj x y) ↔
      ((H.Adj (e a) (e x) ↔ H.Adj (e a) (e y)) ↔ H.Adj (e x) (e y))) : Nonempty (G ≃g H) := by
  have all (x : V) : H.Adj (e a) (e x) ↔ G.Adj a x := by
    by_cases xa : x = a
    · subst x; simp
    by_cases xb : x = b
    · subst x; exact ab
    exact edge x xa xb
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  have h := par x y
  rw [all, all] at h
  tauto

omit [Fintype V] in
private lemma read_sign {a v w : V} (h : v ≠ a)
    (e : switch G v ≃g switch H w) (h' : e a ≠ w) {x : V} (hx : x ≠ a) :
    (if x = v then ¬ G.Adj a x else G.Adj a x) ↔
      (if e x = w then ¬ H.Adj (e a) (e x) else H.Adj (e a) (e x)) := by
  simpa [adjacency_switch, h.symm, h', hx.symm, e.injective.ne hx.symm] using
    (e.map_rel_iff (a := a) (b := x)).symm

end FixedPair

private lemma obstruction (one : H1) (both : H2)
    {X : Type} [Fintype X] [DecidableEq X] (K : SimpleGraph X) (D : Finset X)
    (z : X → ℤ) (sign : ∀ x, z x = 1 ∨ z x = -1)
    (size : 3 ≤ Fintype.card X) (inD : D.Nonempty) (outD : ∃ x, x ∉ D)
    (τ : X ≃ X)
    (cards : ∀ a : X, ∃ f : Equiv.Perm X,
      (∀ x y, K.Adj (f x) (f y) ↔ K.Adj x y) ∧
      (∀ x, f x ∈ D ↔ x ∈ D) ∧
      ∀ x, (if x = a then -z x else z x) = -(if f x = τ a then -z (f x) else z (f x))) :
    ∃ g : Equiv.Perm X, (∀ x y, K.Adj (g x) (g y) ↔ K.Adj x y) ∧
      (∀ x, g x ∈ D ↔ x ∈ D) ∧ ∀ x, z (g x) = -z x := by
  let Γ := univ.filter (fun g : Equiv.Perm X =>
    (∀ x y, K.Adj (g x) (g y) ↔ K.Adj x y) ∧ ∀ x, g x ∈ D ↔ x ∈ D)
  have em (g : Equiv.Perm X) : g ∈ Γ ↔
      (∀ x y, K.Adj (g x) (g y) ↔ K.Adj x y) ∧ ∀ x, g x ∈ D ↔ x ∈ D := by simp [Γ]
  have hid : Equiv.refl X ∈ Γ := (em _).mpr ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  have zero := odd_moment Γ z τ (by
    intro a
    obtain ⟨f, hK, hD, hz⟩ := cards a
    refine ⟨f, ?_, hz⟩
    intro g
    rw [em, em]
    simp only [Equiv.trans_apply, hK, hD])
  have bal := balanced Γ ⟨_, hid⟩ z (by
    intro x
    simpa using zero {x} (by simp) (by simp; omega))
  have bd := bal D (fun g hg x => ((em g).mp hg).2 x |>.symm)
  have ba := bal univ (by simp)
  let P := univ.filter (fun x => z x = 1)
  have hk : Fintype.card X = 2 * P.card := by
    simpa only [card_univ] using half_size z sign univ ba
  by_contra! h
  obtain ⟨ho, hm⟩ := top_moment Γ hid z sign zero P (by simp [P]) hk (by
    intro g hg rev
    obtain ⟨a,b⟩ := (em g).mp hg
    obtain ⟨x,hx⟩ := h g a b
    exact hx (rev x))
  have h3 : 3 ≤ P.card := by have := Nat.odd_iff.mp ho; omega
  have result : ∃ Q : Finset X, Odd Q.card ∧ Q.card < P.card ∧
      (∑ g ∈ Γ, ∏ x ∈ Q, z (g x)) ≠ 0 := by
    by_cases small : D.card = 2 ∨ Fintype.card X = D.card + 2
    · exact one X K D z sign hk ho h3 bd small bal hm
    have ev := half_size z sign D bd
    have hp := inD.card_pos
    have lt : D.card < Fintype.card X := (card_lt_iff_ne_univ _).mpr (by
      obtain ⟨x,hx⟩ := outD
      intro hu
      exact hx (hu.symm ▸ mem_univ x))
    exact both X K D z sign hk ho h3 bd (by omega) (by omega) bal hm
  obtain ⟨Q,hq,hl,ne⟩ := result
  exact ne (zero Q hq (by omega))

private lemma sign_transfer {p q : Prop} [Decidable p] [Decidable q]
    {u v : Prop} [Decidable u] [Decidable v]
    (h : (if p then ¬u else u) ↔ (if q then v else ¬v)) :
    (if p then -(if u then (1:ℤ) else -1) else (if u then 1 else -1)) =
    -(if q then -(if v then 1 else -1) else (if v then 1 else -1)) := by
  split_ifs at * <;> simp_all

private lemma mark_transfer {u v p q r : Prop}
    (h : ((u ↔ r) ↔ v) ↔ ((p ↔ r) ↔ q)) : (u ↔ v) ↔ (p ↔ q) := by tauto

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R1.H2 := by
  intro one both V _ _ G H _ _ hn hdeck _ _ hfix
  obtain ⟨a,b,hab,fa,fb,_⟩ := hfix
  obtain ⟨σ,hs⟩ := hdeck
  let e := fun v => (hs v).some
  by_contra no
  have ha (x : V) : e x a = e a a := agrees_on_fixed_vertex (e a) (e x) a fa
  have hb (x : V) : e x b = e a b := agrees_on_fixed_vertex (e a) (e x) b fb
  obtain ⟨sa,sb⟩ := match_pair hn σ e no hab ha hb
  let inside := fun x : V => x ≠ a ∧ x ≠ b
  let X := Subtype inside
  have size : 3 ≤ Fintype.card X := by
    have h : (univ.filter inside) = univ \ ({a,b} : Finset V) := by
      ext x
      simp [inside, not_or]
    change 3 ≤ Fintype.card {x : V // inside x}
    rw [Fintype.card_subtype, h, card_sdiff_of_subset (subset_univ _), card_univ]
    simp [hab]
    omega
  let t := σ.trans (e a).toEquiv.symm
  have ta : t a = b := by
    change (e a).toEquiv.symm (σ a) = b
    exact (e a).toEquiv.symm_apply_eq.mpr sa
  have tb : t b = a := by
    change (e a).toEquiv.symm (σ b) = a
    exact (e a).toEquiv.symm_apply_eq.mpr sb
  let τ : X ≃ X := t.subtypeEquiv (by
    intro x
    have e1 : t x = a ↔ x = b := by rw [← tb, t.injective.eq_iff]
    have e2 : t x = b ↔ x = a := by rw [← ta, t.injective.eq_iff]
    simp only [ne_eq, e1, e2, and_comm])
  let R := fun (x y : V) => ((G.Adj a x ↔ G.Adj a y) ↔ G.Adj x y)
  let K : SimpleGraph X := {
    Adj := fun x y => R x.val y.val
    symm := by
      constructor
      intro x y
      dsimp [R]
      rw [G.adj_comm x.val y.val]; tauto
    loopless := by constructor; intro x; simp [R] }
  let D := univ.filter (fun x : X => G.Adj a x.val ↔ G.Adj b x.val)
  have mark (x : X) : x ∈ D ↔ (G.Adj a x.val ↔ G.Adj b x.val) := by simp [D]
  have inD : D.Nonempty := by
    obtain ⟨x,xa,xb,hx⟩ := split_classes G hab fa True
    exact ⟨⟨x,xa,xb⟩,(mark _).mpr (hx.mpr trivial)⟩
  have outD : ∃ x, x ∉ D := by
    obtain ⟨x,xa,xb,hx⟩ := split_classes G hab fa False
    exact ⟨⟨x,xa,xb⟩,fun h => hx.mp ((mark _).mp h)⟩
  let z := fun x : X => if G.Adj a x.val then (1:ℤ) else -1
  have sign (x : X) : z x = 1 ∨ z x = -1 := by dsimp [z]; split <;> simp
  have flip (x : X) : H.Adj (e a a) (e a x.val) ↔ ¬G.Adj a x.val :=
    twice_flip hab (e a) sa x.property.1 x.property.2
  obtain ⟨g,kg,dg,zg⟩ := obstruction one both K D z sign size inD outD τ (by
    intro u
    let f := (e u.val).toEquiv.trans (e a).toEquiv.symm
    have restore (x : V) : e a (f x) = e u.val x := (e a).toEquiv.apply_symm_apply _
    have af : f a = a := (e a).injective ((restore a).trans (ha _))
    have bf : f b = b := (e a).injective ((restore b).trans (hb _))
    let r : X ≃ X := f.subtypeEquiv (by
      intro x
      have ax : f x = a ↔ x = a := by exact (show f x = a ↔ f x = f a by rw [af]).trans f.injective.eq_iff
      have bx : f x = b ↔ x = b := by exact (show f x = b ↔ f x = f b by rw [bf]).trans f.injective.eq_iff
      simp [ax, bx])
    have par (x y : V) : R x y ↔ R (f x) (f y) := by
      have p := parity_of_card_iso (e a) a (f x) (f y)
      change R (f x) (f y) ↔ ((H.Adj (e a a) (e a (f x)) ↔ H.Adj (e a a) (e a (f y))) ↔
        H.Adj (e a (f x)) (e a (f y))) at p
      rw [restore, restore, ← ha u.val] at p
      exact (parity_of_card_iso (e u.val) a x y).trans p.symm
    refine ⟨r, fun x y => (par x.val y.val).symm, ?_, ?_⟩
    · intro x
      rw [mark, mark]
      have h := par x.val b
      simp only [R, bf, G.adj_comm x.val b, G.adj_comm (f x.val) b] at h
      exact (mark_transfer h).symm
    · intro x
      have hw : e u.val a ≠ σ u.val := by
        rw [ha, ← sb]
        exact σ.injective.ne u.property.2.symm
      have s := read_sign u.property.1 (e u.val) hw x.property.1
      have addr : e u.val x.val = e a (r x).val := (restore _).symm
      have rel : e u.val x.val = σ u.val ↔ r x = τ u := by
        rw [addr, Subtype.ext_iff]
        exact (e a).toEquiv.eq_symm_apply.symm
      simp only [rel] at s
      rw [ha, addr, flip] at s
      apply sign_transfer
      have xu : x.val = u.val ↔ x = u := Subtype.ext_iff.symm
      simpa only [xu, not_not] using s)
  let j : V ≃ V := Equiv.Perm.ofSubtype (p := inside) g
  have ja : j a = a := Equiv.Perm.ofSubtype_apply_of_not_mem g (by simp [inside])
  have jb : j b = b := Equiv.Perm.ofSubtype_apply_of_not_mem g (by simp [inside])
  have ji (x : X) : j x.val = (g x).val := Equiv.Perm.ofSubtype_apply_of_mem g x.property
  have ab : H.Adj (e a a) (e a b) ↔ G.Adj a b := by
    have h := (e a).map_rel_iff (a := a) (b := b)
    have hit : e a a = σ a ∨ e a b = σ a := .inr sa.symm
    rw [adjacency_switch, adjacency_switch, if_pos hit,
      if_pos (show a = a ∨ b = a from .inl rfl), and_iff_right ((e a).injective.ne hab),
      and_iff_right hab] at h
    exact not_iff_not.mp h
  refine no (recover_iso (a := a) (b := b) (j.trans (e a).toEquiv) ?_ ?_ ?_)
  · change H.Adj (e a (j a)) (e a (j b)) ↔ G.Adj a b
    rw [ja, jb]
    exact ab
  · intro x xa xb
    let u : X := ⟨x,xa,xb⟩
    change H.Adj (e a (j a)) (e a (j u.val)) ↔ G.Adj a u.val
    rw [ja, ji, flip]
    have h := zg u
    dsimp [z] at h
    by_cases l : G.Adj a (g u).val <;> by_cases r : G.Adj a u.val <;> simp [l,r] at h ⊢
  · intro x y
    have jr (x y : V) : R x y ↔ R (j x) (j y) := by
      have sym (u v : V) : R u v ↔ R v u := by
        simp only [R, G.adj_comm u v]
        clear * - u v G a
        tauto
      have left (x : V) : R x b ↔ R (j x) (j b) := by
        rw [jb]
        by_cases xa : x = a
        · rw [xa, ja]
        by_cases xb : x = b
        · rw [xb, jb]
        let u : X := ⟨x,xa,xb⟩
        have m := dg u
        rw [mark, mark] at m
        change R u.val b ↔ R (j u.val) b
        rw [ji]
        simp only [R, G.adj_comm u.val b, G.adj_comm (g u).val b]
        clear * - m
        tauto
      by_cases xa : x = a
      · simp [xa, ja, R]
      by_cases ya : y = a
      · simp [ya, ja, R, G.adj_comm]
      by_cases xb : x = b
      · rw [xb]; exact (sym b y).trans ((left y).trans (sym _ _))
      by_cases yb : y = b
      · rw [yb]; exact left x
      let u : X := ⟨x,xa,xb⟩
      let v : X := ⟨y,ya,yb⟩
      change R u.val v.val ↔ R (j u.val) (j v.val)
      rw [ji, ji]
      exact (kg u v).symm
    have pp := parity_of_card_iso (e a) a (j x) (j y)
    dsimp only [Equiv.trans_apply]
    rw [ja]
    exact (jr x y).trans pp

end OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R1_H2_R1
