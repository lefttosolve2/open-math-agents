import FormalConjectures.ErdosProblems.«596»
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod

open Finset SimpleGraph

namespace OMA.E596

private noncomputable def deg {A B : Type*} (R : A → B → Prop) (T : Finset B) (a : A) : ℕ := by
  classical exact (T.filter (R a)).card

private noncomputable def cnt {A B : Type*} (R : A → B → Prop) (S : Finset A) (T : Finset B) : ℕ :=
  ∑ a ∈ S, deg R T a

private lemma cnt_swap {A B : Type*} (R : A → B → Prop) (S : Finset A) (T : Finset B) :
    cnt R S T = cnt (fun b a => R a b) T S := by
  classical simp only [cnt, deg, card_filter]; exact sum_comm

private lemma dense_core {A B : Type*} (R : A → B → Prop) (d : ℕ) (S : Finset A) (T : Finset B)
    (h : d * (S.card + T.card) < cnt R S T) :
    ∃ U V, U.Nonempty ∧ (∀ a ∈ U, d < deg R V a) ∧ (∀ b ∈ V, d < deg (fun b a => R a b) U b) := by
  classical
  have hex : ∃ k, ∃ U V, U.card + V.card = k ∧ d * k < cnt R U V := ⟨_, S, T, rfl, h⟩
  obtain ⟨U, V, hk, hd⟩ := Nat.find_spec hex
  have hmin X Y (hxy : X.card + Y.card < Nat.find hex) : cnt R X Y ≤ d * (X.card + Y.card) :=
    by_contra fun hc => Nat.find_min hex hxy ⟨X, Y, rfl, Nat.lt_of_not_ge hc⟩
  refine ⟨U, V, by_contra fun hu => by simp [not_nonempty_iff_eq_empty.1 hu, cnt] at hd, fun a ha => ?_, fun b hb => ?_⟩
  · have := card_erase_add_one ha; have := hmin (U.erase a) V (by omega)
    have := sum_erase_add U (deg R V) ha; change cnt R (U.erase a) V + deg R V a = cnt R U V at this
    nlinarith
  · have := card_erase_add_one hb; have h1 := hmin U (V.erase b) (by omega)
    rw [cnt_swap] at h1 hd
    have := sum_erase_add V (deg (fun b a => R a b) U) hb
    change cnt (fun b a => R a b) (V.erase b) U + deg (fun b a => R a b) U b = cnt (fun b a => R a b) V U at this
    nlinarith

private lemma emb_nb {A B : Type*} (R : A → B → Prop) (T : Finset B) (a : A) (d : ℕ) (h : d ≤ deg R T a) :
    ∃ f : Fin d ↪ B, ∀ i, f i ∈ T ∧ R a (f i) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (by simpa [deg] using h : Fintype.card (Fin d) ≤ Fintype.card ↥(T.filter (R a)))
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => mem_filter.1 (f i).2⟩

private lemma er_deg {A B : Type*} [DecidableEq B] (R : A → B → Prop) (T : Finset B) (a : A) (b : B) (d : ℕ)
    (h : d < deg R T a) : d ≤ deg R (T.erase b) a := by
  classical
  have he : (T.erase b).filter (R a) = (T.filter (R a)).erase b := by ext x; simp [and_comm, and_left_comm]
  simp only [deg, he] at h ⊢; have := pred_card_le_card_erase (s := T.filter (R a)) (a := b); omega

private lemma sextuple {A B : Type*} [Fintype B] (R : A → B → Prop) (d : ℕ) (U : Finset A) (V : Finset B)
    (hU : U.Nonempty) (hl : ∀ a ∈ U, d < deg R V a) (hr : ∀ b ∈ V, d < deg (fun b a => R a b) U b)
    (hcard : Fintype.card B < d ^ 3) (hrect : ∀ a a' b b', R a b → R a' b → R a b' → R a' b' → a = a' ∨ b = b') :
    ∃ a a' a'' b b' b'', a ≠ a' ∧ a ≠ a'' ∧ a' ≠ a'' ∧ b ≠ b' ∧ b ≠ b'' ∧ b' ≠ b'' ∧
      R a b ∧ R a' b ∧ R a' b' ∧ R a'' b' ∧ R a'' b'' ∧ R a b'' := by
  classical
  obtain ⟨a, ha⟩ := hU
  obtain ⟨f, hf⟩ := emb_nb R V a d (hl a ha).le
  choose g hg using fun i : Fin d => emb_nb (fun b a => R a b) (U.erase a) (f i) d (er_deg _ U (f i) a d (hr _ (hf i).1))
  choose t ht using fun i j : Fin d => emb_nb R (V.erase (f i)) (g i j) d (er_deg R V (g i j) (f i) d (hl _ (mem_erase.1 (hg i j).1).2))
  have hnot : ¬ Function.Injective (fun w : Fin d × Fin d × Fin d => t w.1 w.2.1 w.2.2) := fun hinj => by
    have hc := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact (not_le_of_gt hcard) (by simpa [pow_succ, Nat.mul_assoc] using hc)
  obtain ⟨⟨i, j, k⟩, ⟨i', j', k'⟩, heq, hw⟩ := Function.not_injective_iff.1 hnot
  dsimp only at heq
  have htg' := heq ▸ (ht i' j' k').2
  have hag := (mem_erase.1 (hg i j).1).1; have htb := (mem_erase.1 (ht i j k).1).1
  have hi : i ≠ i' := fun h => by
    subst h; have := (g i).injective ((hrect _ _ _ _ (hg i j).2 (hg i j').2 (ht i j k).2 htg').resolve_right htb.symm)
    subst this; exact hw (by rw [(t i j).injective heq])
  have hbb : f i ≠ f i' := fun h => hi (f.injective h)
  have hgg : g i j ≠ g i' j' := fun h => hag ((hrect _ _ _ _ (hg i j).2 (hf i).2 (h ▸ (hg i' j').2) (hf i').2).resolve_right hbb)
  exact ⟨a, g i j, g i' j', f i, t i j k, f i', hag.symm, (mem_erase.1 (hg i' j').1).1.symm, hgg,
    htb.symm, hbb, heq.symm ▸ (mem_erase.1 (ht i' j' k').1).1, (hf i).2, (hg i j).2, (ht i j k).2, htg', (hg i' j').2, (hf i').2⟩

private def bip {A B : Type*} (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj | .inl a, .inr b | .inr b, .inl a => R a b | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

private lemma free_four {A B : Type*} (R : A → B → Prop)
    (hrect : ∀ a a' b b', R a b → R a' b → R a b' → R a' b' → a = a' ∨ b = b') : (cycleGraph 4).Free (bip R) := by
  rintro ⟨f⟩
  have h01 : (bip R).Adj (f 0) (f 1) := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have h12 : (bip R).Adj (f 1) (f 2) := f.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
  have h23 : (bip R).Adj (f 2) (f 3) := f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  have h30 : (bip R).Adj (f 3) (f 0) := f.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide); have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  cases e0 : f 0 <;> cases e1 : f 1 <;> rw [e0, e1] at h01 <;> simp only [bip] at h01
  all_goals cases e2 : f 2 <;> rw [e1, e2] at h12 <;> simp only [bip] at h12
  all_goals cases e3 : f 3 <;> rw [e2, e3] at h23 <;> simp only [bip] at h23
  all_goals rw [e3, e0] at h30; simp only [bip] at h30; simp only [e0, e2, e1, e3] at h02 h13
  · exact (hrect _ _ _ _ h01 h12 h30 h23).elim (fun h => h02 (congrArg Sum.inl h)) (fun h => h13 (congrArg Sum.inr h))
  · exact (hrect _ _ _ _ h01 h30 h12 h23).elim (fun h => h13 (congrArg Sum.inl h)) (fun h => h02 (congrArg Sum.inr h))

private lemma copy_six {A B : Type*} (H : SimpleGraph (A ⊕ B)) (a a' a'' : A) (b b' b'' : B)
    (ha₁ : a ≠ a') (ha₂ : a ≠ a'') (ha₃ : a' ≠ a'') (hb₁ : b ≠ b') (hb₂ : b ≠ b'') (hb₃ : b' ≠ b'')
    (h₀ : H.Adj (.inl a) (.inr b)) (h₁ : H.Adj (.inl a') (.inr b)) (h₂ : H.Adj (.inl a') (.inr b'))
    (h₃ : H.Adj (.inl a'') (.inr b')) (h₄ : H.Adj (.inl a'') (.inr b'')) (h₅ : H.Adj (.inl a) (.inr b'')) :
    cycleGraph 6 ⊑ H := by
  let f : Fin 6 → A ⊕ B := ![.inl a, .inr b, .inl a', .inr b', .inl a'', .inr b'']
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    all_goals first | exact h₀ | exact h₀.symm | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm | exact h₃ | exact h₃.symm | exact h₄ | exact h₄.symm | exact h₅ | exact h₅.symm | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) hij)
  · intro i j hij; fin_cases i <;> fin_cases j
    all_goals simp [f, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃, Ne.symm ha₁, Ne.symm ha₂, Ne.symm ha₃, Ne.symm hb₁, Ne.symm hb₂, Ne.symm hb₃] at hij ⊢

private def inc {F : Type*} [Field F] (a b : F × F) : Prop := a.2 = b.1 * a.1 + b.2

private lemma inc_rect {F : Type*} [Field F] (a a' b b' : F × F)
    (h1 : inc a b) (h2 : inc a' b) (h3 : inc a b') (h4 : inc a' b') : a = a' ∨ b = b' := by
  unfold inc at *
  by_cases hx : a.1 = a'.1
  · exact .inl (Prod.ext hx (by rw [h1, h2, hx]))
  · have hz : (b.1 - b'.1) * (a.1 - a'.1) = 0 := by linear_combination -h1 + h3 + h2 - h4
    have hs := sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (sub_ne_zero.2 hx))
    exact .inr (Prod.ext hs (by rw [hs] at h1; exact add_left_cancel (h1.symm.trans h3)))

private lemma deg_inc {F : Type*} [Field F] [Fintype F] (a : F × F) : deg inc (univ : Finset (F × F)) a = Fintype.card F := by
  classical
  refine card_bij' (fun b _ => b.1) (fun s _ => (s, a.2 - s * a.1)) (fun _ _ => mem_univ _)
    (fun s _ => by simp [inc, add_sub_cancel])
    (fun b hb => Prod.ext rfl (by have h := (mem_filter.1 hb).2; dsimp; rw [inc] at h; rw [h, add_sub_cancel_left]))
    (fun _ _ => rfl)

private lemma cover_cnt {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (R : A → B → Prop) (Q : I → A → B → Prop) (hc : ∀ a b, R a b → ∃ i, Q i a b) :
    cnt R univ univ ≤ ∑ i, cnt (Q i) univ univ := by
  classical
  simp only [cnt, deg, card_filter]; conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_; conv_rhs => rw [sum_comm]
  refine sum_le_sum fun b _ => ?_; split_ifs with h
  · obtain ⟨i, hi⟩ := hc a b h
    simpa [hi] using single_le_sum (f := fun j : I => if Q j a b then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · exact Nat.zero_le _

end OMA.E596

open OMA.E596 in
theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.C4_C6_finite_ramsey := by
  classical
  intro r hr
  let d := (16 * r) ^ 2
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * r * d) (by dsimp [d]; positivity)
  haveI : Fact p.Prime := ⟨hp⟩
  let A := ZMod p × ZMod p
  let H : SimpleGraph (A ⊕ A) := bip inc
  have hc : Fintype.card A = p * p := by simp [A, ZMod.card]
  have hd : p * p < d ^ 3 := by
    have : p * p ≤ (8 * r) ^ 2 * d ^ 2 := by have := Nat.mul_le_mul hp₂ hp₂; ring_nf at this ⊢; exact this
    have : (8 * r) ^ 2 < d := by dsimp [d]; nlinarith
    have : 0 < d ^ 2 := by dsimp [d]; positivity
    nlinarith
  refine ⟨A ⊕ A, H, free_four inc inc_rect, fun C hC => ?_⟩
  let Q (i : Fin r) (a b : A) := (C i).Adj (.inl a) (.inr b)
  have hsub (i : Fin r) : C i ≤ H := hC.1.symm ▸ le_iSup C i
  have hlarge : ∃ i, d * ((univ : Finset A).card + (univ : Finset A).card) < cnt (Q i) univ univ := by
    by_contra! h
    have hall := cover_cnt inc Q (fun a b hab => by have : H.Adj (.inl a) (.inr b) := hab; rwa [hC.1, iSup_adj] at this)
    have htot : cnt (A := A) inc univ univ = p * p * p := by
      simp only [cnt]; rw [sum_congr rfl fun a _ => deg_inc (F := ZMod p) a]; simp [hc, ZMod.card]
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => h i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hc] at hsum
    have : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have : r * (d * (p * p + p * p)) < p * p * p := by nlinarith
    omega
  obtain ⟨i, hi⟩ := hlarge
  obtain ⟨U, V, hU, hl, hr'⟩ := dense_core (Q i) d univ univ hi
  obtain ⟨a, a', a'', b, b', b'', h1, h2, h3, h4, h5, h6, e0, e1, e2, e3, e4, e5⟩ :=
    sextuple (Q i) d U V hU hl hr' (hc ▸ hd) fun a a' b b' x1 x2 x3 x4 =>
      inc_rect a a' b b' (hsub i x1) (hsub i x2) (hsub i x3) (hsub i x4)
  exact ⟨i, copy_six (C i) a a' a'' b b' b'' h1 h2 h3 h4 h5 h6 e0 e1 e2 e3 e4 e5⟩
