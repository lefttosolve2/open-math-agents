import OMAStatements.S_oeis_a326714

/-!
# Disproof of OEIS A326714

Jeon and Khovanova defined k-symmetry and derived the necessary divisibility
condition for the order. For k = 4, exact pattern frequencies would make the
signs on any two distinct unordered pairs uncorrelated under a uniform vertex
relabeling. The squared sum of all signs then has a positive mean from the
diagonal terms, although the signed sum is identically zero.
-/

namespace A326714Disproof

open OMA.S_oeis_a326714 Finset
open scoped BigOperators

noncomputable section
open Classical

private def sign {V : Type} [DecidableEq V] (G : SimpleGraph V) (u v : V) : ℤ :=
  if u = v then 0 else if G.Adj u v then 1 else -1

private theorem sign_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    sign G u v = sign G v u := by
  simp only [sign, eq_comm (a := u), G.adj_comm (v := u)]

private theorem sign_comap {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph W) (f : V ↪ W) (u v : V) :
    sign (G.comap f) u v = sign G (f u) (f v) := by
  simp [sign, f.injective.eq_iff]

private def isPair {V : Type} (u v a b : V) : Prop :=
  (a = u ∧ b = v) ∨ (a = v ∧ b = u)

private def toggle {V : Type} (u v : V) (huv : u ≠ v) (G : SimpleGraph V) : SimpleGraph V where
  Adj a b := if isPair u v a b then ¬ G.Adj a b else G.Adj a b
  symm := ⟨by
    intro a b hab
    have h : isPair u v a b ↔ isPair u v b a := by unfold isPair; tauto
    rw [← h, G.adj_comm (v := a)]
    exact hab⟩
  loopless := ⟨by
    intro a
    have h : ¬ isPair u v a a := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact huv h
      · exact huv h.symm
    simp [h]⟩

private theorem toggle_twice {V : Type} (u v : V) (huv : u ≠ v) :
    Function.Involutive (toggle u v huv) := by
    intro G
    ext a b
    by_cases h : isPair u v a b <;> simp [toggle, h]

private def togglePerm {V : Type} (u v : V) (huv : u ≠ v) : Equiv.Perm (SimpleGraph V) where
  toFun := toggle u v huv
  invFun := toggle u v huv
  left_inv := toggle_twice u v huv
  right_inv := toggle_twice u v huv

private theorem toggle_sign {V : Type} [DecidableEq V] {u v : V} (h : u ≠ v)
    (G : SimpleGraph V) : sign (toggle u v h G) u v = -sign G u v := by
  by_cases ha : G.Adj u v <;> simp [sign, toggle, isPair, h, ha]

private theorem toggle_sign_other {V : Type} [DecidableEq V] {u v a b : V}
    (h : u ≠ v) (h' : ¬ isPair u v a b) (G : SimpleGraph V) :
    sign (toggle u v h G) a b = sign G a b := by
  simp [sign, toggle, h']

private theorem sum_negated_by {T : Type} [Fintype T]
    (e : Equiv.Perm T) (f : T → ℤ) (h : ∀ t, f (e t) = -f t) : ∑ t, f t = 0 := by
  have he : (∑ t, f (e t)) = ∑ t, f t := Equiv.sum_comp e f
  simp_rw [h, Finset.sum_neg_distrib] at he
  omega

private theorem uniform_sum {A B : Type} [Fintype A] [Fintype B]
    (projection : A → B) (size : ℕ)
    (hsize : ∀ b, Nat.card {a // projection a = b} = size)
    (f : B → ℤ) (hf : ∑ b, f b = 0) :
    ∑ a, f (projection a) = 0 := by
  rw [← Finset.sum_fiberwise' univ projection f]
  have hfilter (b : B) : (univ.filter (fun a => projection a = b)).card = size := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hsize b
  simp only [Finset.sum_const, nsmul_eq_mul, hfilter, ← Finset.mul_sum, hf, mul_zero]

private theorem uniform_induced {m : ℕ} (G : SimpleGraph (Fin m)) (hs : isKSymmetric 4 G)
    (f : SimpleGraph (Fin 4) → ℤ) (hf : ∑ H, f H = 0) :
    ∑ e : Fin 4 ↪ Fin m, f (G.comap e) = 0 := by
  apply uniform_sum (fun e : Fin 4 ↪ Fin m => G.comap e)
    (inducedCount (⊥ : SimpleGraph (Fin 4)) G) _ f hf
  intro H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : univ.filter (fun e : Fin 4 ↪ Fin m => G.comap e = H) =
      univ.filter (fun e : Fin 4 ↪ Fin m => ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl i j
      rfl
    · intro h
      ext i j
      exact (h i j).symm
  rw [he]
  change inducedCount H G = inducedCount ⊥ G
  have hH := hs H
  have hbot := hs ⊥
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hH.trans hbot.symm)

private def restrict {m : ℕ} (b : Fin 4 ↪ Fin m) (p : Equiv.Perm (Fin m)) :
    Fin 4 ↪ Fin m :=
  b.trans p.toEmbedding

private theorem uniform_restriction {m : ℕ} (b : Fin 4 ↪ Fin m)
    (f : (Fin 4 ↪ Fin m) → ℤ) (hf : ∑ e, f e = 0) :
    ∑ p : Equiv.Perm (Fin m), f (restrict b p) = 0 := by
  apply uniform_sum (restrict b) (Nat.card {p // restrict b p = b}) _ f hf
  intro e
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair b e b.injective e.injective
  let E : {p // restrict b p = b} ≃ {p // restrict b p = e} := {
    toFun p := ⟨p.val.trans q, by
      apply Function.Embedding.ext
      intro i
      change q (p.val (b i)) = e i
      rw [show p.val (b i) = b i from congrArg (fun g : Fin 4 ↪ Fin m => g i) p.property, hq]⟩
    invFun p := ⟨p.val.trans q.symm, by
      apply Function.Embedding.ext
      intro i
      change q.symm (p.val (b i)) = b i
      rw [show p.val (b i) = e i from congrArg (fun g : Fin 4 ↪ Fin m => g i) p.property,
        ← hq, q.symm_apply_apply]⟩
    left_inv p := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact q.symm_apply_apply (p.val i)
    right_inv p := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact q.apply_symm_apply (p.val i)
  }
  exact (Nat.card_congr E).symm

private theorem embedding_cover {m : ℕ} (hm : 4 ≤ m) (a : Fin 4 → Fin m) :
    ∃ (b : Fin 4 ↪ Fin m) (i : Fin 4 → Fin 4), ∀ j, b (i j) = a j := by
  let s := univ.image a
  have hs : s.card ≤ 4 := Finset.card_image_le.trans (by simp)
  obtain ⟨t, hst, _, ht⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs (show 4 ≤ (univ : Finset (Fin m)).card by simpa using hm)
  let g := t.equivFinOfCardEq ht
  refine ⟨g.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
    fun j => g ⟨a j, hst (Finset.mem_image_of_mem a (Finset.mem_univ j))⟩, ?_⟩
  intro j
  simp

private theorem first_moment {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    (hs : isKSymmetric 4 G) (u v : Fin m) :
    ∑ p : Equiv.Perm (Fin m), sign G (p u) (p v) = 0 := by
  by_cases huv : u = v
  · subst v
    simp [sign]
  obtain ⟨b, i, hi⟩ := embedding_cover hm ![u, v, u, v]
  have hiu : b (i 0) = u := hi 0
  have hiv : b (i 1) = v := hi 1
  have hij : i 0 ≠ i 1 := by
    intro h
    apply huv
    rw [← hiu, ← hiv, h]
  let f : SimpleGraph (Fin 4) → ℤ := fun H => sign H (i 0) (i 1)
  have hf : ∑ H, f H = 0 :=
    sum_negated_by (togglePerm (i 0) (i 1) hij) f (toggle_sign hij)
  have hp := uniform_restriction b _ (uniform_induced G hs f hf)
  simpa [f, sign_comap, restrict, hiu, hiv] using hp

private theorem mixed_moment {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    (hs : isKSymmetric 4 G) {u v a b : Fin m} (huv : u ≠ v)
    (hab : ¬ isPair u v a b) :
    ∑ p : Equiv.Perm (Fin m), sign G (p u) (p v) * sign G (p a) (p b) = 0 := by
  obtain ⟨e, i, hi⟩ := embedding_cover hm ![u, v, a, b]
  have h₀ : e (i 0) = u := hi 0
  have h₁ : e (i 1) = v := hi 1
  have h₂ : e (i 2) = a := hi 2
  have h₃ : e (i 3) = b := hi 3
  have hij : i 0 ≠ i 1 := by
    intro h
    apply huv
    rw [← h₀, ← h₁, h]
  have hpair : ¬ isPair (i 0) (i 1) (i 2) (i 3) := by
    rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · apply hab
      exact Or.inl ⟨h₂.symm.trans ((congrArg e h).trans h₀), h₃.symm.trans ((congrArg e h').trans h₁)⟩
    · apply hab
      exact Or.inr ⟨h₂.symm.trans ((congrArg e h).trans h₁), h₃.symm.trans ((congrArg e h').trans h₀)⟩
  let f : SimpleGraph (Fin 4) → ℤ := fun H => sign H (i 0) (i 1) * sign H (i 2) (i 3)
  have hf : ∑ H, f H = 0 := by
    apply sum_negated_by (togglePerm (i 0) (i 1) hij) f
    intro H
    change sign (toggle (i 0) (i 1) hij H) (i 0) (i 1) *
      sign (toggle (i 0) (i 1) hij H) (i 2) (i 3) = -_
    rw [toggle_sign hij, toggle_sign_other hij hpair, neg_mul]
  have hp := uniform_restriction e _ (uniform_induced G hs f hf)
  simpa [f, sign_comap, restrict, h₀, h₁, h₂, h₃] using hp

/-- A finite graph with at least four vertices cannot be exactly 4-symmetric. -/
theorem no_four_symmetric {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    (hs : isKSymmetric 4 G) : False := by
  let signed (p : Equiv.Perm (Fin m)) (e : Fin m × Fin m) : ℤ := sign G (p e.1) (p e.2)
  let T (p : Equiv.Perm (Fin m)) : ℤ := ∑ e, signed p e
  let idPerm : Equiv.Perm (Fin m) := Equiv.refl _
  have hconst (p : Equiv.Perm (Fin m)) : T p = T idPerm :=
    (Equiv.prodCongr p p).sum_comp (signed idPerm)
  have htotal : ∑ p, T p = 0 := by
    unfold T
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ => first_moment hm G hs e.1 e.2
  have hn : (0 : ℤ) < Fintype.card (Equiv.Perm (Fin m)) := by exact_mod_cast Fintype.card_pos
  simp_rw [hconst] at htotal
  have hz : T idPerm = 0 := by
    simpa [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn] using htotal
  let second (e f : Fin m × Fin m) : ℤ :=
    ∑ p : Equiv.Perm (Fin m), signed p e * signed p f
  have hnonneg (e f : Fin m × Fin m) : 0 ≤ second e f := by
    rcases e with ⟨u, v⟩
    rcases f with ⟨a, b⟩
    by_cases huv : u = v
    · subst v
      simp [second, signed, sign]
    by_cases hab : isPair u v a b
    · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a; subst b
        exact Finset.sum_nonneg fun p _ => mul_self_nonneg _
      · subst a; subst b
        apply Finset.sum_nonneg
        intro p _
        change 0 ≤ sign G (p u) (p v) * sign G (p v) (p u)
        rw [sign_symm G (p v) (p u)]
        exact mul_self_nonneg _
    · exact le_of_eq (mixed_moment hm G hs huv hab).symm
  have hsum : ∑ e, ∑ f, second e f = 0 := by
    calc
      _ = ∑ p, T p * T p := by
        simp only [second, T, Finset.sum_mul_sum]
        calc
          _ = ∑ e, ∑ p, ∑ f, signed p e * signed p f :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = 0 := by simp_rw [hconst, hz, zero_mul, Finset.sum_const_zero]
  let e : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have he (p : Equiv.Perm (Fin m)) : signed p e * signed p e = 1 := by
    have h : e.1 ≠ e.2 := fun h => by
      have h' := congrArg Fin.val h
      simp [e] at h'
    by_cases ha : G.Adj (p e.1) (p e.2) <;> simp [signed, sign, h, ha]
  have hpos : 0 < second e e := by
    simp_rw [second, he, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact hn
  have hle : second e e ≤ ∑ f, second e f :=
    single_le_sum (fun f _ => hnonneg e f) (Finset.mem_univ e)
  have hle' : (∑ f, second e f) ≤ ∑ e', ∑ f, second e' f :=
    single_le_sum (fun e' _ => Finset.sum_nonneg fun f _ => hnonneg e' f) (Finset.mem_univ e)
  omega

end

end A326714Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326714.main) := by
  intro h
  obtain ⟨hm, G, hs⟩ := (h 4 (by decide)).1
  exact A326714Disproof.no_four_symmetric hm G hs
