import OMAReductions.R_opg_chords_of_longest_cycles_R1

/-!
Proof of Thomassen (1997): Every longest cycle in a 3-connected cubic graph has a chord.

This file proves `OMA.R_opg_chords_of_longest_cycles_R1.H1` in four self-contained modules:
1. `FleischnerStiebitz`: Fleischner-Stiebitz theorem (1992) via an elementary integer finite-difference
   Alon-Tarsi argument and a Klein-4 involution on Eulerian orientations.
2. `ThomasonLollipop`: Thomason lollipop theorem (1978) for a cycle with an independent set `I`
   whose complement has odd degrees and no chords.
3. `ThomassenStrongInd`: Strong induction on vertices of `I` of green degree 2 to produce a
   Hamiltonian cycle of the auxiliary graph where some `x ∈ I` has green degree 1.
4. `ThomassenLift`: Structural extraction of the components outside a chordless longest cycle,
   application of Fleischner-Stiebitz and Thomassen strong induction, and segment lifting to
   produce a strictly longer cycle, contradiction.
-/

namespace FleischnerStiebitz

open Finset BigOperators

section Helpers

/-- If `f` is a fixed-point-free involution on `S` and `g x + g (f x) ≡ 2 [MOD 4]`
(as integers, i.e., `(g x + g (f x)) % 4 = 2`), then `(∑ x ∈ S, g x) % 4 = (S.card : ℤ) % 4`. -/
lemma sum_mod_four_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (g : α → ℤ)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x)
    (hpair : ∀ x ∈ S, (g x + g (f x)) % 4 = 2) :
    (∑ x ∈ S, g x) % 4 = (S.card : ℤ) % 4 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      have hne_fx : f x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_er : f x ∈ S.erase x := mem_erase.mpr ⟨hne_fx, hfx⟩
      have hcardS' : S'.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := card_erase_add_one hfx_er
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (mem_erase.mp hy).1
        have hy2 : y ∈ S.erase x := (mem_erase.mp hy).2
        have hy3 : y ≠ x := (mem_erase.mp hy2).1
        have hyS : y ∈ S := (mem_erase.mp hy2).2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro heq
          apply hy3
          have := congrArg f heq
          rw [hinv y hyS, hinv x hx] at this
          exact this
        · intro heq
          apply hy1
          have := congrArg f heq
          rw [hinv y hyS] at this
          exact this
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hih := ih S'.card (by omega) S' hmem'
        (fun y hy => hinv y (hsub hy))
        (fun y hy => hne y (hsub hy))
        (fun y hy => hpair y (hsub hy)) rfl
      have hsum : ∑ y ∈ S, g y = g x + g (f x) + ∑ y ∈ S', g y := by
        have h1 : ∑ y ∈ S, g y = g x + ∑ y ∈ S.erase x, g y := (add_sum_erase S g hx).symm
        have h2 : ∑ y ∈ S.erase x, g y = g (f x) + ∑ y ∈ S', g y :=
          (add_sum_erase (S.erase x) g hfx_er).symm
        omega
      have hp := hpair x hx
      rw [hsum]
      omega
    · rw [not_nonempty_iff_eq_empty] at hneS
      subst hneS
      subst hn
      simp

/-- If `f` and `h` are commuting involutions on `S` generating 4-element orbits
(`f x ≠ x`, `h x ≠ x`, `f x ≠ h x`), then `4 ∣ S.card`. -/
lemma four_dvd_card_of_klein_four {α : Type*} [DecidableEq α]
    (S : Finset α) (f h : α → α)
    (hf_mem : ∀ x ∈ S, f x ∈ S) (hh_mem : ∀ x ∈ S, h x ∈ S)
    (hf_inv : ∀ x ∈ S, f (f x) = x) (hh_inv : ∀ x ∈ S, h (h x) = x)
    (hcomm : ∀ x ∈ S, f (h x) = h (f x))
    (hf_ne : ∀ x ∈ S, f x ≠ x) (hh_ne : ∀ x ∈ S, h x ≠ x)
    (hfh_ne : ∀ x ∈ S, f x ≠ h x) :
    4 ∣ S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      let orb : Finset α := {x, f x, h x, f (h x)}
      have hfx : f x ∈ S := hf_mem x hx
      have hhx : h x ∈ S := hh_mem x hx
      have hfhx : f (h x) ∈ S := hf_mem (h x) hhx
      have horb_sub : orb ⊆ S := by
        intro y hy
        simp only [orb, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have h1 : x ≠ f x := (hf_ne x hx).symm
      have h2 : x ≠ h x := (hh_ne x hx).symm
      have h3 : x ≠ f (h x) := by
        intro heq
        have := congrArg f heq
        rw [hf_inv (h x) hhx] at this
        exact hfh_ne x hx this
      have h4 : f x ≠ h x := hfh_ne x hx
      have h5 : f x ≠ f (h x) := by
        intro heq
        have := congrArg f heq
        rw [hf_inv x hx, hf_inv (h x) hhx] at this
        exact h2 this
      have h6 : h x ≠ f (h x) := (hf_ne (h x) hhx).symm
      have horb_card : orb.card = 4 := by
        simp [orb, h1, h2, h3, h4, h5, h6]
      set S' : Finset α := S \ orb with hS'
      have hcardS' : S'.card + 4 = S.card := by
        have := card_sdiff_add_card_eq_card horb_sub
        rw [← hS'] at this
        omega
      have hf_orb : ∀ y ∈ orb, f y ∈ orb := by
        intro y hy
        simp only [orb, mem_insert, mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rw [hf_inv x hx]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hf_inv (h x) hhx]; exact Or.inr (Or.inr (Or.inl rfl))
      have hh_orb : ∀ y ∈ orb, h y ∈ orb := by
        intro y hy
        simp only [orb, mem_insert, mem_singleton] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [← hcomm x hx]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hh_inv x hx]; exact Or.inl rfl
        · rw [hcomm x hx, hh_inv (f x) hfx]; exact Or.inr (Or.inl rfl)
      have hsub : S' ⊆ S := sdiff_subset
      have hf_mem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        rw [mem_sdiff] at hy ⊢
        refine ⟨hf_mem y hy.1, fun hfy => hy.2 ?_⟩
        rw [← hf_inv y hy.1]
        exact hf_orb (f y) hfy
      have hh_mem' : ∀ y ∈ S', h y ∈ S' := by
        intro y hy
        rw [mem_sdiff] at hy ⊢
        refine ⟨hh_mem y hy.1, fun hhy => hy.2 ?_⟩
        rw [← hh_inv y hy.1]
        exact hh_orb (h y) hhy
      have hih := ih S'.card (by omega) S' hf_mem' hh_mem'
        (fun y hy => hf_inv y (hsub hy))
        (fun y hy => hh_inv y (hsub hy))
        (fun y hy => hcomm y (hsub hy))
        (fun y hy => hf_ne y (hsub hy))
        (fun y hy => hh_ne y (hsub hy))
        (fun y hy => hfh_ne y (hsub hy)) rfl
      omega
    · rw [not_nonempty_iff_eq_empty] at hneS
      subst hneS
      subst hn
      simp

/-- If `f` is a fixed-point-free involution on `S` preserving `g : α → ZMod 2`,
then `∑ x ∈ S, g x = 0` in `ZMod 2`. -/
lemma sum_zmod2_eq_zero_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (g : α → ZMod 2)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x)
    (heq : ∀ x ∈ S, g (f x) = g x) :
    ∑ x ∈ S, g x = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      set S' : Finset α := (S.erase x).erase (f x) with hS'
      have hfx_er : f x ∈ S.erase x := mem_erase.mpr ⟨hne x hx, hfx⟩
      have hcardS' : S'.card + 2 = S.card := by
        have h1 := card_erase_add_one hx
        have h2 := card_erase_add_one hfx_er
        rw [← hS'] at h2
        omega
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (mem_erase.mp hy).1
        have hy2 : y ∈ S.erase x := (mem_erase.mp hy).2
        have hy3 : y ≠ x := (mem_erase.mp hy2).1
        have hyS : y ∈ S := (mem_erase.mp hy2).2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h
          apply hy3
          have := congrArg f h
          rw [hinv y hyS, hinv x hx] at this
          exact this
        · intro h
          apply hy1
          have := congrArg f h
          rw [hinv y hyS] at this
          exact this
      have hih := ih S'.card (by omega) S' hmem'
        (fun y hy => hinv y (hsub hy))
        (fun y hy => hne y (hsub hy))
        (fun y hy => heq y (hsub hy)) rfl
      rw [← add_sum_erase S g hx, ← add_sum_erase (S.erase x) g hfx_er, hih, add_zero, heq x hx]
      exact CharTwo.add_self_eq_zero (g x)
    · rw [not_nonempty_iff_eq_empty] at hneS
      subst hneS
      subst hn
      simp

end Helpers

section CrossingModTwo

/-- Whether `x` lies strictly between `a` and `b` in the linear order on `Fin N`. -/
def between {N : ℕ} (a b x : Fin N) : ZMod 2 :=
  if (a.val < x.val ∧ x.val < b.val) ∨ (b.val < x.val ∧ x.val < a.val) then 1 else 0

/-- Whether the chord `{a, b}` crosses the chord `{c, d}` on the circle `Fin N`. -/
def crosses {N : ℕ} (a b c d : Fin N) : ZMod 2 :=
  between a b c + between a b d

lemma between_symm {N : ℕ} (a b x : Fin N) : between a b x = between b a x := by
  unfold between
  congr 1
  exact propext or_comm

lemma crosses_symm_left {N : ℕ} (a b c d : Fin N) : crosses a b c d = crosses b a c d := by
  simp [crosses, between_symm]

lemma crosses_symm_right {N : ℕ} (a b c d : Fin N) : crosses a b c d = crosses a b d c := by
  simp [crosses, add_comm]

lemma crosses_symm {N : ℕ} {a b c d : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crosses a b c d = crosses c d a b := by
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  unfold crosses between
  split_ifs <;> first | rfl | omega

/-- The two remaining elements of `Fin 3` when `z` is excluded. -/
def other1 (z : Fin 3) : Fin 3 := z + 1
def other2 (z : Fin 3) : Fin 3 := z + 2

lemma tri_pair_cross_sum {N : ℕ} (u v w c d : Fin N)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huc : u ≠ c) (hud : u ≠ d) (hvc : v ≠ c) (hvd : v ≠ d)
    (hwc : w ≠ c) (hwd : w ≠ d) (hcd : c ≠ d) :
    crosses v w c d + crosses u w c d + crosses u v c d = 0 := by
  rw [crosses_symm hvw hvc hvd hwc hwd hcd,
      crosses_symm huw huc hud hwc hwd hcd,
      crosses_symm huv huc hud hvc hvd hcd]
  unfold crosses
  have h : (between c d v + between c d w) + (between c d u + between c d w) +
      (between c d u + between c d v) =
      (between c d u + between c d u) + (between c d v + between c d v) +
      (between c d w + between c d w) := by ring
  rw [h]
  simp [CharTwo.add_self_eq_zero]

variable {m : ℕ} (e : Fin m × Fin 3 ≃ Fin (3 * m))

/-- Crossing indicator between triangle `j` (excluding `z j`) and triangle `k` (excluding `z k`). -/
def triCross (j k : Fin m) (zj zk : Fin 3) : ZMod 2 :=
  crosses (e (j, other1 zj)) (e (j, other2 zj)) (e (k, other1 zk)) (e (k, other2 zk))

lemma triCross_symm {j k : Fin m} (hjk : j ≠ k) (zj zk : Fin 3) :
    triCross e j k zj zk = triCross e k j zk zj := by
  unfold triCross
  have hne1 : other1 zj ≠ other2 zj := by fin_cases zj <;> decide
  have hne2 : other1 zk ≠ other2 zk := by fin_cases zk <;> decide
  apply crosses_symm
  · intro h; exact hne1 (Prod.mk.inj (e.injective h)).2
  · intro h; exact hjk (Prod.mk.inj (e.injective h)).1
  · intro h; exact hjk (Prod.mk.inj (e.injective h)).1
  · intro h; exact hjk (Prod.mk.inj (e.injective h)).1
  · intro h; exact hjk (Prod.mk.inj (e.injective h)).1
  · intro h; exact hne2 (Prod.mk.inj (e.injective h)).2

lemma sum_triCross_left {j k : Fin m} (hjk : j ≠ k) (zk : Fin 3) :
    ∑ zj : Fin 3, triCross e j k zj zk = 0 := by
  rw [Fin.sum_univ_three]
  unfold triCross other1 other2
  have hne : ∀ a b : Fin 3, a ≠ b → e (j, a) ≠ e (j, b) := fun a b hab h =>
    hab (Prod.mk.inj (e.injective h)).2
  have hne_jk : ∀ a b : Fin 3, e (j, a) ≠ e (k, b) := fun a b h =>
    hjk (Prod.mk.inj (e.injective h)).1
  have hne_k : e (k, zk + 1) ≠ e (k, zk + 2) := fun h => by
    have := (Prod.mk.inj (e.injective h)).2
    fin_cases zk <;> simp at this
  have hsum := tri_pair_cross_sum (e (j, 0)) (e (j, 1)) (e (j, 2))
    (e (k, zk + 1)) (e (k, zk + 2))
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
    (hne_jk 0 _) (hne_jk 0 _) (hne_jk 1 _) (hne_jk 1 _) (hne_jk 2 _) (hne_jk 2 _) hne_k
  have h1 : crosses (e (j, 1 + 1)) (e (j, 1 + 2)) (e (k, zk + 1)) (e (k, zk + 2)) =
      crosses (e (j, 0)) (e (j, 2)) (e (k, zk + 1)) (e (k, zk + 2)) := by
    rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide, crosses_symm_left]
  have h2 : crosses (e (j, 2 + 1)) (e (j, 2 + 2)) (e (k, zk + 1)) (e (k, zk + 2)) =
      crosses (e (j, 0)) (e (j, 1)) (e (k, zk + 1)) (e (k, zk + 2)) := by
    rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
  rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide, h1, h2]
  exact hsum

/-- Number of valid flat-vertex choices `z : Fin m → Fin 3` is odd! -/
def IsValidFlat (z : Fin m → Fin 3) : Prop :=
  ∀ j : Fin m, ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) = 0

instance : DecidablePred (IsValidFlat e) := by
  intro z; unfold IsValidFlat; infer_instance

lemma card_validFlat_odd : Odd (univ.filter (IsValidFlat e)).card := by
  -- Show (card : ZMod 2) = 1
  suffices h : ((univ.filter (IsValidFlat e)).card : ZMod 2) = 1 by
    rw [Nat.odd_iff]
    have h2 : (univ.filter (IsValidFlat e)).card % 2 = 1 := by
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast, ZMod.val_one] using this
    exact h2
  -- Express card mod 2 as ∑ z, ∏ j, (1 + ∑ k ≠ j, triCross e j k (z j) (z k))
  have hcard : ((univ.filter (IsValidFlat e)).card : ZMod 2) =
      ∑ z : Fin m → Fin 3, ∏ j : Fin m, (1 + ∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) := by
    rw [card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : IsValidFlat e z
    · simp only [hz, ↓reduceIte, Nat.cast_one]
      exact (Finset.prod_eq_one fun j _ => by rw [hz j, add_zero]).symm
    · simp only [hz, ↓reduceIte, Nat.cast_zero]
      unfold IsValidFlat at hz
      push Not at hz
      obtain ⟨j, hj⟩ := hz
      have hj1 : ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) = 1 := by
        generalize ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) = s at hj ⊢
        fin_cases s
        · contradiction
        · rfl
      exact (Finset.prod_eq_zero (mem_univ j) (by rw [hj1]; decide)).symm
  rw [hcard]
  -- Expand ∏ j, (1 + ∑ k ≠ j, ...) using Finset.prod_add
  have hexp : ∀ z : Fin m → Fin 3,
      ∏ j : Fin m, (1 + ∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) =
      ∑ S : Finset (Fin m), ∏ j ∈ S, ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) := by
    intro z
    have hcomm : ∀ j : Fin m, (1 + ∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) =
        (∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) + 1 := fun j => add_comm _ _
    simp_rw [hcomm]
    rw [Finset.prod_add]
    rw [show (univ : Finset (Fin m)).powerset = univ by ext s; simp]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  -- Separate S = ∅ from S ≠ ∅
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]
  have h_empty : (∑ _z : Fin m → Fin 3, ∏ j ∈ (∅ : Finset (Fin m)),
      ∑ k ∈ univ.erase j, triCross e j k (_z j) (_z k)) = 1 := by
    simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : ((3 ^ m : ℕ) : ZMod 2) = (3 : ZMod 2) ^ m := by push_cast; rfl
    rw [this, show (3 : ZMod 2) = 1 by decide, one_pow]
  rw [h_empty]
  suffices hrest : ∀ S ∈ univ.erase (∅ : Finset (Fin m)),
      (∑ z : Fin m → Fin 3, ∏ j ∈ S, ∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) = 0 by
    rw [Finset.sum_eq_zero hrest, add_zero]
  intro S hS
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
  -- Expand ∏ j ∈ S, ∑ k ∈ univ.erase j into ∑ f ∈ F
  let F : Finset (Fin m → Fin m) :=
    univ.filter fun f => (∀ j ∈ S, f j ≠ j) ∧ (∀ j ∉ S, f j = j)
  have hpi2 : ∀ z : Fin m → Fin 3,
      (∏ j ∈ S, ∑ k ∈ univ.erase j, triCross e j k (z j) (z k)) =
      ∑ f ∈ F, ∏ j ∈ S, triCross e j (f j) (z j) (z (f j)) := by
    intro z
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun f _ j => if h : j ∈ S then f j h else j) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_filter]
      refine ⟨mem_univ _, fun j hj => ?_, fun j hj => by simp [hj]⟩
      simp only [hj, ↓reduceDIte]
      exact (mem_erase.mp (mem_pi.mp hf j hj)).1
    · intro f1 _ f2 _ heq
      funext j hj
      have := congrFun heq j
      simpa [hj] using this
    · intro g hg
      rw [mem_filter] at hg
      refine ⟨fun j _ => g j, mem_pi.mpr fun j hj => mem_erase.mpr ⟨hg.2.1 j hj, mem_univ _⟩, ?_⟩
      funext j
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, hg.2.2 j hj]
    · intro f _
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [j.2]
  simp_rw [hpi2]
  rw [Finset.sum_comm]
  -- Define Sigma(f) := ∑ z, ∏ j ∈ S, triCross e j (f j) (z j) (z (f j))
  let Sigma (f : Fin m → Fin m) : ZMod 2 :=
    ∑ z : Fin m → Fin 3, ∏ j ∈ S, triCross e j (f j) (z j) (z (f j))
  change ∑ f ∈ F, Sigma f = 0
  -- Lemma: if v ∈ S has no preimage in S under f (i.e. ∀ u ∈ S, f u ≠ v), then Sigma f = 0!
  have h_no_in : ∀ f ∈ F, ∀ v ∈ S, (∀ u ∈ S, f u ≠ v) → Sigma f = 0 := by
    intro f hf v hv hno
    have hfv : f v ≠ v := (mem_filter.mp hf).2.1 v hv
    let eZ : (Fin m → Fin 3) ≃ Fin 3 × ({x : Fin m // x ≠ v} → Fin 3) :=
      { toFun := fun z => (z v, fun x => z x.1)
        invFun := fun p x => if h : x = v then p.1 else p.2 ⟨x, h⟩
        left_inv := fun z => by funext x; by_cases h : x = v <;> simp [h]
        right_inv := fun ⟨c, g⟩ => by
          ext
          · simp
          · rename_i x; simp [x.2] }
    change ∑ z : Fin m → Fin 3, ∏ j ∈ S, triCross e j (f j) (z j) (z (f j)) = 0
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun g _ => ?_
    let z0 : Fin m → Fin 3 := fun x => if h : x = v then 0 else g ⟨x, h⟩
    have heZ : ∀ c : Fin 3, eZ.symm (c, g) = Function.update z0 v c := by
      intro c; funext x
      by_cases hx : x = v
      · subst hx; simp [eZ, z0]
      · simp [eZ, z0, hx]
    have hfac : ∀ c : Fin 3,
        (∏ j ∈ S, triCross e j (f j) (eZ.symm (c, g) j) (eZ.symm (c, g) (f j))) =
        triCross e v (f v) c (z0 (f v)) *
        ∏ j ∈ S.erase v, triCross e j (f j) (z0 j) (z0 (f j)) := by
      intro c
      rw [heZ c, ← Finset.mul_prod_erase S _ hv]
      congr 1
      · simp [Function.update_self, Function.update_of_ne hfv]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjv : j ≠ v := (mem_erase.mp hj).1
        have hfjv : f j ≠ v := hno j (mem_erase.mp hj).2
        simp [Function.update_of_ne hjv, Function.update_of_ne hfjv]
    simp_rw [hfac, ← Finset.sum_mul]
    rw [sum_triCross_left e hfv.symm (z0 (f v)), zero_mul]
  -- Filter F to maps surjective onto S (hence bijective on S and on Fin m)
  let F_surj : Finset (Fin m → Fin m) := F.filter (fun f => ∀ v ∈ S, ∃ u ∈ S, f u = v)
  have h_kill_nonsurj : ∑ f ∈ F, Sigma f = ∑ f ∈ F_surj, Sigma f := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun f hf hnot => ?_
    simp only [F_surj, mem_filter, hf, true_and, not_forall, not_exists] at hnot
    obtain ⟨v, hv, hno⟩ := hnot
    exact h_no_in f hf v hv (fun u hu heq => hno u ⟨hu, heq⟩)
  rw [h_kill_nonsurj]
  have h_bij : ∀ f ∈ F_surj, Function.Bijective f ∧ (∀ u ∈ S, f u ∈ S) := by
    intro f hf
    have hfF : f ∈ F := (mem_filter.mp hf).1
    have hsurj : ∀ v ∈ S, ∃ u ∈ S, f u = v := (mem_filter.mp hf).2
    have hout : ∀ j ∉ S, f j = j := (mem_filter.mp hfF).2.2
    have hsub : S ⊆ S.image f := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := hsurj v hv
      exact mem_image_of_mem f hu
    have himg_eq : S.image f = S :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le) |>.symm
    have hmemS : ∀ u ∈ S, f u ∈ S := fun u hu => by
      rw [← himg_eq]; exact mem_image_of_mem f hu
    have hinjS : Set.InjOn f S :=
      Finset.injOn_of_card_image_eq (by rw [himg_eq])
    have hinj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact hinjS hx hy hxy
      · exfalso; rw [hout y hy] at hxy; exact hy (hxy ▸ hmemS x hx)
      · exfalso; rw [hout x hx] at hxy; exact hx (hxy.symm ▸ hmemS y hy)
      · rw [hout x hx, hout y hy] at hxy; exact hxy
    exact ⟨(Finite.injective_iff_bijective).mp hinj, hmemS⟩
  -- Lemma: if f ∈ F_surj has a 2-cycle v ∈ S with f (f v) = v, then Sigma f = 0!
  have h_two_cycle : ∀ f ∈ F_surj, ∀ v ∈ S, f (f v) = v → Sigma f = 0 := by
    intro f hf v hv hffv
    have hfF : f ∈ F := (mem_filter.mp hf).1
    obtain ⟨hbij, hmemS⟩ := h_bij f hf
    set w := f v
    have hw : w ∈ S := hmemS v hv
    have hwv : w ≠ v := (mem_filter.mp hfF).2.1 v hv
    have hfw : f w = v := hffv
    let eZ : (Fin m → Fin 3) ≃ Fin 3 × ({x : Fin m // x ≠ v} → Fin 3) :=
      { toFun := fun z => (z v, fun x => z x.1)
        invFun := fun p x => if h : x = v then p.1 else p.2 ⟨x, h⟩
        left_inv := fun z => by funext x; by_cases h : x = v <;> simp [h]
        right_inv := fun ⟨c, g⟩ => by
          ext
          · simp
          · rename_i x; simp [x.2] }
    change ∑ z : Fin m → Fin 3, ∏ j ∈ S, triCross e j (f j) (z j) (z (f j)) = 0
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun g _ => ?_
    let z0 : Fin m → Fin 3 := fun x => if h : x = v then 0 else g ⟨x, h⟩
    have heZ : ∀ c : Fin 3, eZ.symm (c, g) = Function.update z0 v c := by
      intro c; funext x
      by_cases hx : x = v
      · subst hx; simp [eZ, z0]
      · simp [eZ, z0, hx]
    have hw_er : w ∈ S.erase v := mem_erase.mpr ⟨hwv, hw⟩
    have hfac : ∀ c : Fin 3,
        (∏ j ∈ S, triCross e j (f j) (eZ.symm (c, g) j) (eZ.symm (c, g) (f j))) =
        triCross e v w c (z0 w) *
        ∏ j ∈ (S.erase v).erase w, triCross e j (f j) (z0 j) (z0 (f j)) := by
      intro c
      rw [heZ c, ← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase (S.erase v) _ hw_er,
        ← mul_assoc]
      congr 1
      · have h1 : triCross e v w (Function.update z0 v c v) (Function.update z0 v c w) =
            triCross e v w c (z0 w) := by
          simp [Function.update_self, Function.update_of_ne hwv]
        have h2 : triCross e w (f w) (Function.update z0 v c w) (Function.update z0 v c (f w)) =
            triCross e v w c (z0 w) := by
          rw [hfw, Function.update_of_ne hwv, Function.update_self]
          exact triCross_symm e hwv (z0 w) c
        rw [h1, h2]
        generalize triCross e v w c (z0 w) = t
        fin_cases t <;> rfl
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjw : j ≠ w := (mem_erase.mp hj).1
        have hjv : j ≠ v := (mem_erase.mp (mem_erase.mp hj).2).1
        have hfjv : f j ≠ v := fun h => hjw (hbij.injective (h.trans hfw.symm))
        simp [Function.update_of_ne hjv, Function.update_of_ne hfjv]
    simp_rw [hfac, ← Finset.sum_mul]
    rw [sum_triCross_left e hwv.symm (z0 w), zero_mul]
  -- Filter F_surj to 2-cycle-free derangements
  let F_good : Finset (Fin m → Fin m) := F_surj.filter (fun f => ∀ v ∈ S, f (f v) ≠ v)
  have h_kill_two : ∑ f ∈ F_surj, Sigma f = ∑ f ∈ F_good, Sigma f := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun f hf hnot => ?_
    simp only [F_good, mem_filter, hf, true_and, not_forall, Classical.not_not] at hnot
    obtain ⟨v, hv, hffv⟩ := hnot
    exact h_two_cycle f hf v hv hffv
  rw [h_kill_two]
  -- Fixed-point-free involution f ↦ Function.invFun f on F_good preserving Sigma
  have : Nonempty (Fin m) := ⟨hSne.choose⟩
  refine sum_zmod2_eq_zero_of_involution F_good Function.invFun Sigma ?_ ?_ ?_ ?_
  · intro f hf
    have hfS : f ∈ F_surj := (mem_filter.mp hf).1
    have hfF : f ∈ F := (mem_filter.mp hfS).1
    have hno2 : ∀ v ∈ S, f (f v) ≠ v := (mem_filter.mp hf).2
    obtain ⟨hbij, hmemS⟩ := h_bij f hfS
    have hli : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hbij.injective
    have hri : ∀ y, f (Function.invFun f y) = y := Function.rightInverse_invFun hbij.surjective
    have hg_memS : ∀ v ∈ S, Function.invFun f v ∈ S := by
      intro v hv
      by_contra hnot
      have hout := (mem_filter.mp hfF).2.2 (Function.invFun f v) hnot
      rw [hri v] at hout
      exact hnot (hout ▸ hv)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j hj heq
      have := congrArg f heq
      rw [hri j] at this
      exact (mem_filter.mp hfF).2.1 j hj this.symm
    · intro j hj
      have hfj : f j = j := (mem_filter.mp hfF).2.2 j hj
      calc Function.invFun f j = Function.invFun f (f j) := by rw [hfj]
        _ = j := hli j
    · intro v hv
      exact ⟨f v, hmemS v hv, hli v⟩
    · intro v hv heq
      have h1 := congrArg f heq
      rw [hri (Function.invFun f v)] at h1
      have h2 := congrArg f h1
      rw [hri v] at h2
      exact hno2 v hv h2.symm
  · intro f hf
    have hfS : f ∈ F_surj := (mem_filter.mp hf).1
    obtain ⟨hbij, _⟩ := h_bij f hfS
    have hli : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hbij.injective
    have hri : ∀ y, f (Function.invFun f y) = y := Function.rightInverse_invFun hbij.surjective
    have hbij_g : Function.Bijective (Function.invFun f) :=
      ⟨fun x y h => by have := congrArg f h; rwa [hri, hri] at this,
       fun x => ⟨f x, hli x⟩⟩
    funext x
    have := Function.rightInverse_invFun hbij_g.surjective x
    have h2 := congrArg f this
    rw [hri] at h2
    exact h2
  · intro f hf heq
    obtain ⟨v, hv⟩ := hSne
    have hfS : f ∈ F_surj := (mem_filter.mp hf).1
    have hno2 : ∀ v ∈ S, f (f v) ≠ v := (mem_filter.mp hf).2
    obtain ⟨hbij, _⟩ := h_bij f hfS
    have h1 := Function.leftInverse_invFun hbij.injective v
    rw [heq] at h1
    exact hno2 v hv h1
  · intro f hf
    have hfS : f ∈ F_surj := (mem_filter.mp hf).1
    have hfF : f ∈ F := (mem_filter.mp hfS).1
    obtain ⟨hbij, hmemS⟩ := h_bij f hfS
    have hli : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hbij.injective
    refine Finset.sum_congr rfl fun z _ => ?_
    symm
    refine Finset.prod_bij (fun j _ => f j) (fun j hj => hmemS j hj)
      (fun a _ b _ h => hbij.injective h) ?_ ?_
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := (mem_filter.mp hfS).2 b hb
      exact ⟨a, ha, rfl⟩
    · intro j hj
      rw [hli j]
      exact triCross_symm e ((mem_filter.mp hfF).2.1 j hj).symm (z j) (z (f j))

end CrossingModTwo

section EulerianAndAlonTarsi

/-- Arcs of the 4-regular directed multigraph `D` on `Fin (3 * m)`:
`Sum.inl i` is the cycle arc `i → i + 1`, and `Sum.inr (j, a)` is the triangle arc
`e (j, a) → e (j, a + 1)`. -/
abbrev Arc (m : ℕ) := Fin (3 * m) ⊕ (Fin m × Fin 3)

variable {m : ℕ} (e : Fin m × Fin 3 ≃ Fin (3 * m))

def arcSrc : Arc m → Fin (3 * m)
  | Sum.inl i => i
  | Sum.inr (j, a) => e (j, a)

def arcTgt [NeZero (3 * m)] : Arc m → Fin (3 * m)
  | Sum.inl i => i + 1
  | Sum.inr (j, a) => e (j, a + 1)

def outDeg (E : Finset (Arc m)) (v : Fin (3 * m)) : ℕ :=
  (E.filter (fun a => arcSrc e a = v)).card

def inDeg [NeZero (3 * m)] (E : Finset (Arc m)) (v : Fin (3 * m)) : ℕ :=
  (E.filter (fun a => arcTgt e a = v)).card

def IsEulerian [NeZero (3 * m)] (E : Finset (Arc m)) : Prop :=
  ∀ v : Fin (3 * m), outDeg e E v = inDeg e E v

instance [NeZero (3 * m)] : DecidablePred (IsEulerian e) := by
  intro E; unfold IsEulerian; infer_instance

lemma filter_arcSrc_univ (v : Fin (3 * m)) :
    (univ.filter (fun a : Arc m => arcSrc e a = v)) = {Sum.inl v, Sum.inr (e.symm v)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  cases a with
  | inl i =>
    simp [arcSrc]
  | inr p =>
    rcases p with ⟨j, c⟩
    simp only [arcSrc, reduceCtorEq, false_or, Sum.inr.injEq]
    constructor
    · intro h; rw [← h, Equiv.symm_apply_apply]
    · intro h; rw [h, Equiv.apply_symm_apply]

lemma filter_arcTgt_univ [NeZero (3 * m)] (v : Fin (3 * m)) :
    (univ.filter (fun a : Arc m => arcTgt e a = v)) =
      {Sum.inl (v - 1), Sum.inr ((e.symm v).1, (e.symm v).2 - 1)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  cases a with
  | inl i =>
    simp only [arcTgt, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · intro h; rw [← h, add_sub_cancel_right]
    · intro h; rw [h, sub_add_cancel]
  | inr p =>
    rcases p with ⟨j, c⟩
    simp only [arcTgt, reduceCtorEq, false_or, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · intro h
      have h1 : (j, c + 1) = e.symm v := by rw [← h, Equiv.symm_apply_apply]
      have hj : j = (e.symm v).1 := congrArg Prod.fst h1
      have hc : c + 1 = (e.symm v).2 := congrArg Prod.snd h1
      exact ⟨hj, by rw [← hc, add_sub_cancel_right]⟩
    · rintro ⟨rfl, rfl⟩
      rw [sub_add_cancel, Prod.mk.eta, Equiv.apply_symm_apply]

lemma outDeg_eq_add (E : Finset (Arc m)) (v : Fin (3 * m)) :
    outDeg e E v =
      (if Sum.inl v ∈ E then 1 else 0) + (if Sum.inr (e.symm v) ∈ E then 1 else 0) := by
  unfold outDeg
  have hsub : E.filter (fun a => arcSrc e a = v) =
      (univ.filter (fun a => arcSrc e a = v)).filter (fun a => a ∈ E) := by
    ext a; simp [and_comm]
  rw [hsub, filter_arcSrc_univ]
  have hne : (Sum.inl v : Arc m) ≠ Sum.inr (e.symm v) := by simp
  by_cases h1 : Sum.inl v ∈ E <;> by_cases h2 : Sum.inr (e.symm v) ∈ E <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]

lemma inDeg_eq_add [NeZero (3 * m)] (E : Finset (Arc m)) (v : Fin (3 * m)) :
    inDeg e E v =
      (if Sum.inl (v - 1) ∈ E then 1 else 0) +
      (if Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ E then 1 else 0) := by
  unfold inDeg
  have hsub : E.filter (fun a => arcTgt e a = v) =
      (univ.filter (fun a => arcTgt e a = v)).filter (fun a => a ∈ E) := by
    ext a; simp [and_comm]
  rw [hsub, filter_arcTgt_univ]
  have hne : (Sum.inl (v - 1) : Arc m) ≠ Sum.inr ((e.symm v).1, (e.symm v).2 - 1) := by simp
  by_cases h1 : Sum.inl (v - 1) ∈ E <;>
    by_cases h2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ E <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]

lemma outDeg_le_two (E : Finset (Arc m)) (v : Fin (3 * m)) : outDeg e E v ≤ 2 := by
  rw [outDeg_eq_add]; split_ifs <;> omega

lemma inDeg_le_two [NeZero (3 * m)] (E : Finset (Arc m)) (v : Fin (3 * m)) : inDeg e E v ≤ 2 := by
  rw [inDeg_eq_add]; split_ifs <;> omega

lemma outDeg_compl (E : Finset (Arc m)) (v : Fin (3 * m)) :
    outDeg e Eᶜ v = 2 - outDeg e E v := by
  rw [outDeg_eq_add, outDeg_eq_add]
  simp only [mem_compl]
  split_ifs <;> omega

lemma inDeg_compl [NeZero (3 * m)] (E : Finset (Arc m)) (v : Fin (3 * m)) :
    inDeg e Eᶜ v = 2 - inDeg e E v := by
  rw [inDeg_eq_add, inDeg_eq_add]
  simp only [mem_compl]
  split_ifs <;> omega

lemma isEulerian_compl [NeZero (3 * m)] {E : Finset (Arc m)} (hE : IsEulerian e E) :
    IsEulerian e Eᶜ := by
  intro v
  rw [outDeg_compl, inDeg_compl, hE v]

lemma sum_outDeg (E : Finset (Arc m)) : ∑ v : Fin (3 * m), outDeg e E v = E.card := by
  unfold outDeg
  rw [← Finset.card_biUnion]
  · congr 1; ext a; simp
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [mem_filter] at ha1 ha2
    exact huv (ha1.2.symm.trans ha2.2)

lemma sum_inDeg [NeZero (3 * m)] (E : Finset (Arc m)) : ∑ v : Fin (3 * m), inDeg e E v = E.card := by
  unfold inDeg
  rw [← Finset.card_biUnion]
  · congr 1; ext a; simp
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [mem_filter] at ha1 ha2
    exact huv (ha1.2.symm.trans ha2.2)

/-- Whether all 3 arcs of triangle `j` have the same membership status in `E`. -/
def IsTriConst (E : Finset (Arc m)) (j : Fin m) : Prop :=
  (∀ a : Fin 3, Sum.inr (j, a) ∈ E) ∨ (∀ a : Fin 3, Sum.inr (j, a) ∉ E)

instance : DecidablePred (fun j => IsTriConst (m := m) E j) := by
  intro j; unfold IsTriConst; infer_instance

lemma isTriConst_compl (E : Finset (Arc m)) (j : Fin m) :
    IsTriConst Eᶜ j ↔ IsTriConst E j := by
  unfold IsTriConst
  simp only [mem_compl, not_not]
  tauto

/-- The 3 arcs of triangle `j`. -/
def triArcs (j : Fin m) : Finset (Arc m) :=
  univ.image (fun a : Fin 3 => Sum.inr (j, a))

lemma mem_triArcs (j : Fin m) (a : Arc m) :
    a ∈ triArcs j ↔ ∃ c : Fin 3, a = Sum.inr (j, c) := by
  unfold triArcs
  simp [eq_comm]

lemma isTriConst_symmDiff_triArcs (E : Finset (Arc m)) (j0 j : Fin m) :
    IsTriConst (symmDiff E (triArcs j0)) j ↔ IsTriConst E j := by
  unfold IsTriConst
  by_cases hj : j = j0
  · subst hj
    have hmem : ∀ a : Fin 3, Sum.inr (j, a) ∈ symmDiff E (triArcs j) ↔ Sum.inr (j, a) ∉ E := by
      intro a
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr (j, a) ∈ triArcs j := (mem_triArcs j _).mpr ⟨a, rfl⟩
      tauto
    simp_rw [hmem, not_not]
    tauto
  · have hmem : ∀ a : Fin 3, Sum.inr (j, a) ∈ symmDiff E (triArcs j0) ↔ Sum.inr (j, a) ∈ E := by
      intro a
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr (j, a) ∉ triArcs j0 := by
        rw [mem_triArcs]; rintro ⟨c, hc⟩; exact hj (Prod.mk.inj (Sum.inr.inj hc)).1
      tauto
    simp_rw [hmem]

lemma isEulerian_symmDiff_triArcs [NeZero (3 * m)] {E : Finset (Arc m)} (hE : IsEulerian e E)
    {j0 : Fin m} (hc : IsTriConst E j0) :
    IsEulerian e (symmDiff E (triArcs j0)) := by
  intro v
  have hv := hE v
  rw [outDeg_eq_add, inDeg_eq_add] at hv ⊢
  have hinl : ∀ i : Fin (3 * m), Sum.inl i ∈ symmDiff E (triArcs j0) ↔ Sum.inl i ∈ E := by
    intro i
    rw [Finset.mem_symmDiff]
    have hi : Sum.inl i ∉ triArcs j0 := by rw [mem_triArcs]; rintro ⟨_, hc⟩; simp at hc
    tauto
  simp_rw [hinl]
  by_cases hj : (e.symm v).1 = j0
  · have h1 : Sum.inr (e.symm v) ∈ symmDiff E (triArcs j0) ↔ Sum.inr (e.symm v) ∉ E := by
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr (e.symm v) ∈ triArcs j0 :=
        (mem_triArcs j0 _).mpr ⟨(e.symm v).2, by rw [← hj, Prod.mk.eta]⟩
      tauto
    have h2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ symmDiff E (triArcs j0) ↔
        Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∉ E := by
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ triArcs j0 :=
        (mem_triArcs j0 _).mpr ⟨(e.symm v).2 - 1, by rw [hj]⟩
      tauto
    rcases hc with hall | hnone
    · have ha1 : Sum.inr (e.symm v) ∈ E := by
        have := hall (e.symm v).2; rwa [← hj, Prod.mk.eta] at this
      have ha2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ E := by
        rw [hj]; exact hall _
      simp only [h1, h2, ha1, ha2, not_true_eq_false, ↓reduceIte] at hv ⊢
      omega
    · have ha1 : Sum.inr (e.symm v) ∉ E := by
        have := hnone (e.symm v).2; rwa [← hj, Prod.mk.eta] at this
      have ha2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∉ E := by
        rw [hj]; exact hnone _
      simp only [h1, h2, ha1, ha2, not_false_eq_true, ↓reduceIte] at hv ⊢
      omega
  · have h1 : Sum.inr (e.symm v) ∈ symmDiff E (triArcs j0) ↔ Sum.inr (e.symm v) ∈ E := by
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr (e.symm v) ∉ triArcs j0 := by
        rw [mem_triArcs]; rintro ⟨c, hc⟩; exact hj (congrArg Prod.fst (Sum.inr.inj hc))
      tauto
    have h2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ symmDiff E (triArcs j0) ↔
        Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ E := by
      rw [Finset.mem_symmDiff]
      have ha : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∉ triArcs j0 := by
        rw [mem_triArcs]; rintro ⟨c, hc⟩; exact hj (congrArg Prod.fst (Sum.inr.inj hc))
      tauto
    simp only [h1, h2]
    exact hv

/-- Cycle indicator flips determined by `z : Fin m → Fin 3`: flips at `e(j, a)` iff `a ≠ z j`. -/
def flipAt (z : Fin m → Fin 3) (v : Fin (3 * m)) : Bool :=
  decide ((e.symm v).2 ≠ z (e.symm v).1)

/-- Canonical cycle indicator in `ZMod 2` starting from `b` at `-1` with flips `flipAt e z`. -/
def cycInd (b : Bool) (z : Fin m → Fin 3) (i : Fin (3 * m)) : ZMod 2 :=
  (if b then 1 else 0) + ∑ v : Fin (3 * m), if v.val ≤ i.val ∧ flipAt e z v then 1 else 0

lemma sum_flipAt_eq_zero (z : Fin m → Fin 3) :
    (∑ v : Fin (3 * m), if flipAt e z v then (1 : ZMod 2) else 0) = 0 := by
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∀ a : Fin 3, flipAt e z (e (j, a)) = decide (a ≠ z j) := fun a => by
    simp [flipAt]
  simp_rw [h1]
  rw [Fin.sum_univ_three]
  generalize z j = c
  fin_cases c <;> decide

lemma cycInd_neg_one [NeZero (3 * m)] (b : Bool) (z : Fin m → Fin 3) :
    cycInd e b z (-1) = if b then 1 else 0 := by
  unfold cycInd
  have hmax : ∀ v : Fin (3 * m), v.val ≤ (-1 : Fin (3 * m)).val := by
    intro v
    have hne : 3 * m ≠ 0 := NeZero.ne (3 * m)
    have hge : 3 ≤ 3 * m := by omega
    have h1 : (1 : Fin (3 * m)).val = 1 := by
      change 1 % (3 * m) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hneg : (-1 : Fin (3 * m)).val = 3 * m - 1 := by
      rw [Fin.val_neg', h1]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  simp_rw [hmax, true_and]
  rw [sum_flipAt_eq_zero, add_zero]

lemma cycInd_step [NeZero (3 * m)] (b : Bool) (z : Fin m → Fin 3) (v : Fin (3 * m)) :
    cycInd e b z v + cycInd e b z (v - 1) = if flipAt e z v then 1 else 0 := by
  by_cases hv : v.val = 0
  · have hv0 : v = 0 := Fin.ext hv
    subst hv0
    rw [zero_sub, cycInd_neg_one]
    unfold cycInd
    have hle0 : ∀ u : Fin (3 * m), u.val ≤ (0 : Fin (3 * m)).val ↔ u = 0 := fun u => by
      constructor
      · intro h; exact Fin.ext (Nat.eq_zero_of_le_zero h)
      · rintro rfl; exact le_rfl
    have hsum0 : (∑ u : Fin (3 * m), if u.val ≤ (0 : Fin (3 * m)).val ∧ flipAt e z u then (1 : ZMod 2) else 0) =
        if flipAt e z 0 then 1 else 0 := by
      rw [← add_sum_erase _ _ (mem_univ (0 : Fin (3 * m)))]
      have hrest : ∑ u ∈ univ.erase (0 : Fin (3 * m)),
          (if u.val ≤ (0 : Fin (3 * m)).val ∧ flipAt e z u then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne : u ≠ 0 := (mem_erase.mp hu).1
        have hnot : ¬ (u.val ≤ (0 : Fin (3 * m)).val ∧ flipAt e z u = true) :=
          fun h => hne ((hle0 u).mp h.1)
        exact if_neg hnot
      rw [hrest, add_zero]
      simp
    rw [hsum0]
    generalize (if b then (1 : ZMod 2) else 0) = c
    generalize (if flipAt e z 0 then (1 : ZMod 2) else 0) = f
    fin_cases c <;> fin_cases f <;> rfl
  · have hpred : (v - 1).val = v.val - 1 :=
      Fin.val_sub_one_of_ne_zero (fun h => hv (by rw [h]; rfl))
    unfold cycInd
    set c : ZMod 2 := if b then 1 else 0
    have hadd : (c + ∑ u : Fin (3 * m), if u.val ≤ v.val ∧ flipAt e z u then (1 : ZMod 2) else 0) +
        (c + ∑ u : Fin (3 * m), if u.val ≤ (v - 1).val ∧ flipAt e z u then (1 : ZMod 2) else 0) =
        ∑ u : Fin (3 * m), ((if u.val ≤ v.val ∧ flipAt e z u then (1 : ZMod 2) else 0) +
          (if u.val ≤ (v - 1).val ∧ flipAt e z u then (1 : ZMod 2) else 0)) := by
      set S1 := ∑ u : Fin (3 * m), if u.val ≤ v.val ∧ flipAt e z u then (1 : ZMod 2) else 0
      set S2 := ∑ u : Fin (3 * m), if u.val ≤ (v - 1).val ∧ flipAt e z u then (1 : ZMod 2) else 0
      have hre : (c + S1) + (c + S2) = (c + c) + (S1 + S2) := by ring
      rw [hre, CharTwo.add_self_eq_zero c, zero_add]
      exact (Finset.sum_add_distrib).symm
    rw [hadd, ← add_sum_erase _ _ (mem_univ v)]
    have hrest : ∑ u ∈ univ.erase v,
        ((if u.val ≤ v.val ∧ flipAt e z u then (1 : ZMod 2) else 0) +
         (if u.val ≤ (v - 1).val ∧ flipAt e z u then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have huv : u.val ≠ v.val := fun h => (mem_erase.mp hu).1 (Fin.ext h)
      have hiff : (u.val ≤ v.val) ↔ (u.val ≤ (v - 1).val) := by rw [hpred]; omega
      simp only [hiff]
      exact CharTwo.add_self_eq_zero _
    rw [hrest, add_zero]
    have hnot : ¬ v.val ≤ (v - 1).val := by rw [hpred]; omega
    simp [hnot]

/-- Key crossing-flip identity: for the two flipping vertices `u = e(j, z j + 1)` and
`w = e(j, z j + 2)` of triangle `j`, `cycInd u + cycInd w = 1 + ∑_{k ≠ j} triCross j k`. -/
lemma cycInd_pair_sum (b : Bool) (z : Fin m → Fin 3) (j : Fin m) :
    cycInd e b z (e (j, other1 (z j))) + cycInd e b z (e (j, other2 (z j))) =
      1 + ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) := by
  set u := e (j, other1 (z j))
  set w := e (j, other2 (z j))
  have huw : u ≠ w := fun h => by
    have h2 := (Prod.mk.inj (e.injective h)).2
    unfold other1 other2 at h2
    generalize z j = c at h2
    fin_cases c <;> simp at h2
  have hfu : flipAt e z u = true := by
    simp only [u, flipAt, Equiv.symm_apply_apply, decide_eq_true_eq, other1]
    generalize z j = c; fin_cases c <;> decide
  have hfw : flipAt e z w = true := by
    simp only [w, flipAt, Equiv.symm_apply_apply, decide_eq_true_eq, other2]
    generalize z j = c; fin_cases c <;> decide
  unfold cycInd
  set c : ZMod 2 := if b then 1 else 0
  have hcomb : (c + ∑ v : Fin (3 * m), if v.val ≤ u.val ∧ flipAt e z v then (1 : ZMod 2) else 0) +
      (c + ∑ v : Fin (3 * m), if v.val ≤ w.val ∧ flipAt e z v then (1 : ZMod 2) else 0) =
      ∑ v : Fin (3 * m), ((if v.val ≤ u.val ∧ flipAt e z v then (1 : ZMod 2) else 0) +
        (if v.val ≤ w.val ∧ flipAt e z v then (1 : ZMod 2) else 0)) := by
    set S1 := ∑ v : Fin (3 * m), if v.val ≤ u.val ∧ flipAt e z v then (1 : ZMod 2) else 0
    set S2 := ∑ v : Fin (3 * m), if v.val ≤ w.val ∧ flipAt e z v then (1 : ZMod 2) else 0
    have hre : (c + S1) + (c + S2) = (c + c) + (S1 + S2) := by ring
    rw [hre, CharTwo.add_self_eq_zero c, zero_add]
    exact (Finset.sum_add_distrib).symm
  rw [hcomb]
  -- Compare termwise to `between u w v` plus the single endpoint max(u, w)
  have hsum_between :
      (∑ v : Fin (3 * m), ((if v.val ≤ u.val ∧ flipAt e z v then (1 : ZMod 2) else 0) +
        (if v.val ≤ w.val ∧ flipAt e z v then (1 : ZMod 2) else 0))) =
      1 + ∑ v : Fin (3 * m), if flipAt e z v then between u w v else 0 := by
    have huv_ne : u.val ≠ w.val := fun h => huw (Fin.ext h)
    by_cases hlt : u.val < w.val
    · rw [← add_sum_erase _ _ (mem_univ w)]
      have hterm_w : ((if w.val ≤ u.val ∧ flipAt e z w then (1 : ZMod 2) else 0) +
          (if w.val ≤ w.val ∧ flipAt e z w then (1 : ZMod 2) else 0)) = 1 := by
        simp [hfw, show ¬ w.val ≤ u.val by omega]
      rw [hterm_w]
      congr 1
      rw [← add_sum_erase _ _ (mem_univ w)]
      have hbw : (if flipAt e z w then between u w w else 0) = 0 := by
        simp [between]
      rw [hbw, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvw : v.val ≠ w.val := fun h => (mem_erase.mp hv).1 (Fin.ext h)
      unfold between
      by_cases hfv : flipAt e z v = true
      · simp only [hfv, and_true, ↓reduceIte]
        by_cases h1 : v.val ≤ u.val <;> by_cases h2 : v.val ≤ w.val <;>
          simp only [h1, h2, ↓reduceIte]
        · have hb : ¬ ((u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val)) := by omega
          rw [if_neg hb]; decide
        · omega
        · have hb : (u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val) := by omega
          rw [if_pos hb]; decide
        · have hb : ¬ ((u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val)) := by omega
          rw [if_neg hb]; decide
      · simp [hfv]
    · have hgt : w.val < u.val := by omega
      rw [← add_sum_erase _ _ (mem_univ u)]
      have hterm_u : ((if u.val ≤ u.val ∧ flipAt e z u then (1 : ZMod 2) else 0) +
          (if u.val ≤ w.val ∧ flipAt e z u then (1 : ZMod 2) else 0)) = 1 := by
        simp [hfu, show ¬ u.val ≤ w.val by omega]
      rw [hterm_u]
      congr 1
      rw [← add_sum_erase _ _ (mem_univ u)]
      have hbu : (if flipAt e z u then between u w u else 0) = 0 := by
        simp [between]
      rw [hbu, zero_add]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvu : v.val ≠ u.val := fun h => (mem_erase.mp hv).1 (Fin.ext h)
      unfold between
      by_cases hfv : flipAt e z v = true
      · simp only [hfv, and_true, ↓reduceIte]
        by_cases h1 : v.val ≤ u.val <;> by_cases h2 : v.val ≤ w.val <;>
          simp only [h1, h2, ↓reduceIte]
        · have hb : ¬ ((u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val)) := by omega
          rw [if_neg hb]; decide
        · have hb : (u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val) := by omega
          rw [if_pos hb]; decide
        · omega
        · have hb : ¬ ((u.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < u.val)) := by omega
          rw [if_neg hb]; decide
      · simp [hfv]
  rw [hsum_between]
  congr 1
  -- Reindex `∑ v, if flipAt e z v then between u w v else 0` over triangles `k : Fin m`
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ j)]
  have htri_sum : ∀ k : Fin m,
      (∑ a : Fin 3, if flipAt e z (e (k, a)) then between u w (e (k, a)) else 0) =
        crosses u w (e (k, other1 (z k))) (e (k, other2 (z k))) := by
    intro k
    have hfl : ∀ a : Fin 3, flipAt e z (e (k, a)) = decide (a ≠ z k) := fun a => by
      simp [flipAt]
    simp_rw [hfl]
    rw [Fin.sum_univ_three]
    unfold crosses other1 other2
    generalize z k = c
    fin_cases c <;> simp [add_comm]
  simp_rw [htri_sum]
  have hself : crosses u w (e (j, other1 (z j))) (e (j, other2 (z j))) = 0 := by
    change crosses u w u w = 0
    simp [crosses, between]
  rw [hself, zero_add]
  rfl

/-- Uniqueness of cycle indicator with prescribed `-1` value and flips. -/
lemma cycInd_unique [NeZero (3 * m)] (b : Bool) (z : Fin m → Fin 3)
    (χ : Fin (3 * m) → ZMod 2)
    (h0 : χ (-1) = if b then 1 else 0)
    (hstep : ∀ v : Fin (3 * m), χ v + χ (v - 1) = if flipAt e z v then 1 else 0) :
    χ = cycInd e b z := by
  funext i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hn : n = 0
    · have hi0 : i = 0 := Fin.ext (hi.trans hn)
      subst hi0
      have h1 := hstep 0
      have h2 := cycInd_step e b z 0
      rw [zero_sub, h0] at h1
      rw [zero_sub, cycInd_neg_one] at h2
      set c : ZMod 2 := if b then 1 else 0
      have hadd : χ 0 + cycInd e b z 0 = 0 := by
        calc χ 0 + cycInd e b z 0
            = (χ 0 + c) + (cycInd e b z 0 + c) := by
                have : (χ 0 + c) + (cycInd e b z 0 + c) = χ 0 + cycInd e b z 0 + (c + c) := by ring
                rw [this, CharTwo.add_self_eq_zero, add_zero]
          _ = 0 := by rw [h1, h2, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp hadd
    · have hpred_val : (i - 1).val = n - 1 := by
        rw [Fin.val_sub_one_of_ne_zero (fun h => hn (by rw [← hi, h]; rfl)), hi]
      have hprev : χ (i - 1) = cycInd e b z (i - 1) :=
        ih (n - 1) (by omega) (i - 1) hpred_val
      have h1 := hstep i
      have h2 := cycInd_step e b z i
      rw [hprev] at h1
      set p := cycInd e b z (i - 1)
      have hadd : χ i + cycInd e b z i = 0 := by
        calc χ i + cycInd e b z i
            = (χ i + p) + (cycInd e b z i + p) := by
                have : (χ i + p) + (cycInd e b z i + p) = χ i + cycInd e b z i + (p + p) := by ring
                rw [this, CharTwo.add_self_eq_zero, add_zero]
          _ = 0 := by rw [h1, h2, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp hadd

/-- Build an arc set from `(b, z)` with `IsValidFlat e z`. -/
def mkEulStarBool (b : Bool) (z : Fin m → Fin 3) : Arc m → Bool
  | Sum.inl i => decide (cycInd e b z i = 1)
  | Sum.inr (j, c) =>
    if cycInd e b z (e (j, other1 (z j))) = 0 then decide (c = other1 (z j))
    else decide (c ≠ other1 (z j))

def mkEulStar (b : Bool) (z : Fin m → Fin 3) : Finset (Arc m) :=
  univ.filter (fun a => mkEulStarBool e b z a = true)

lemma mem_mkEulStar_inl (b : Bool) (z : Fin m → Fin 3) (i : Fin (3 * m)) :
    Sum.inl i ∈ mkEulStar e b z ↔ cycInd e b z i = 1 := by
  rw [mkEulStar, Finset.mem_filter]
  simp [mkEulStarBool]

lemma mem_mkEulStar_inr (b : Bool) (z : Fin m → Fin 3) (j : Fin m) (c : Fin 3) :
    Sum.inr (j, c) ∈ mkEulStar e b z ↔
      (if cycInd e b z (e (j, other1 (z j))) = 0 then c = other1 (z j) else c ≠ other1 (z j)) := by
  rw [mkEulStar, Finset.mem_filter]
  simp only [mem_univ, true_and, mkEulStarBool]
  split_ifs <;> simp

lemma fin3_cases (a b : Fin 3) : b = a ∨ b = other1 a ∨ b = other2 a := by
  unfold other1 other2
  fin_cases a <;> fin_cases b <;> decide

/-- Bijection `EulStar ≃ Bool × ValidFlat`, proving `EulStar.card = 2 * ValidFlat.card`. -/
lemma card_eulStar_eq [NeZero (3 * m)] :
    (univ.filter (fun E : Finset (Arc m) => IsEulerian e E ∧ ∀ j, ¬ IsTriConst E j)).card =
      2 * (univ.filter (IsValidFlat e)).card := by
  let EulStar := univ.filter (fun E : Finset (Arc m) => IsEulerian e E ∧ ∀ j, ¬ IsTriConst E j)
  let VF := univ.filter (IsValidFlat e)
  have hcard_prod : ((univ : Finset Bool) ×ˢ VF).card = 2 * VF.card := by
    rw [Finset.card_product, card_univ, Fintype.card_bool]
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun p _ => mkEulStar e p.1 p.2) ?_ ?_ ?_
  · -- mkEulStar maps Bool × ValidFlat into EulStar
    rintro ⟨b, z⟩ hp
    have hz : IsValidFlat e z := (mem_filter.mp (mem_product.mp hp).2).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · -- IsEulerian
      intro v
      rw [outDeg_eq_add, inDeg_eq_add]
      set j := (e.symm v).1
      set c := (e.symm v).2
      have hv_eq : v = e (j, c) := (Equiv.apply_symm_apply e v).symm
      have hpair : cycInd e b z (e (j, other1 (z j))) + cycInd e b z (e (j, other2 (z j))) = 1 := by
        rw [cycInd_pair_sum, hz j, add_zero]
      have hstep := cycInd_step e b z v
      have hfl : flipAt e z v = decide (c ≠ z j) := rfl
      have hev1 : e.symm v = (j, c) := rfl
      dsimp only
      simp only [hev1, mem_mkEulStar_inl, mem_mkEulStar_inr]
      generalize hcv : cycInd e b z v = cv at hstep ⊢
      generalize hcv1 : cycInd e b z (v - 1) = cv1 at hstep ⊢
      generalize hd : cycInd e b z (e (j, other1 (z j))) = d at hpair ⊢
      generalize hd2 : cycInd e b z (e (j, other2 (z j))) = d2 at hpair ⊢
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases fin3_cases (z j) c with hc0 | hc1 | hc2
      · have hfl_false : flipAt e z v = false := by rw [hfl, hc0]; simp
        rw [hfl_false] at hstep
        have hsub_ne : c - 1 ≠ other1 (z j) := by
          rw [hc0]; unfold other1; generalize z j = zj; fin_cases zj <;> decide
        have hc_ne : c ≠ other1 (z j) := by
          rw [hc0]; unfold other1; generalize z j = zj; fin_cases zj <;> decide
        rcases hz2 cv with rfl | rfl <;> rcases hz2 cv1 with rfl | rfl <;>
          rcases hz2 d with rfl | rfl <;>
          first
          | exact absurd hstep (by decide)
          | simp [hc_ne, hsub_ne]
      · have hfl_true : flipAt e z v = true := by
          rw [hfl, hc1]; unfold other1; generalize z j = zj; fin_cases zj <;> decide
        rw [hfl_true] at hstep
        have hcv_eq_d : cv = d := by rw [← hcv, ← hd, hv_eq, hc1]
        have hsub_ne : c - 1 ≠ other1 (z j) := by
          rw [hc1]; unfold other1; generalize z j = zj; fin_cases zj <;> decide
        subst hcv_eq_d
        rcases hz2 cv with rfl | rfl <;> rcases hz2 cv1 with rfl | rfl <;>
          first
          | exact absurd hstep (by decide)
          | simp [hc1, hsub_ne]
      · have hfl_true : flipAt e z v = true := by
          rw [hfl, hc2]; unfold other2; generalize z j = zj; fin_cases zj <;> decide
        rw [hfl_true] at hstep
        have hcv_eq_d2 : cv = d2 := by rw [← hcv, ← hd2, hv_eq, hc2]
        have hc_ne : c ≠ other1 (z j) := by
          rw [hc2]; unfold other1 other2; generalize z j = zj; fin_cases zj <;> decide
        have hsub_eq : c - 1 = other1 (z j) := by
          rw [hc2]; unfold other1 other2; generalize z j = zj; fin_cases zj <;> decide
        subst hcv_eq_d2
        rcases hz2 cv with rfl | rfl <;> rcases hz2 cv1 with rfl | rfl <;>
          rcases hz2 d with rfl | rfl <;>
          first
          | exact absurd hstep (by decide)
          | exact absurd hpair (by decide)
          | simp [hc_ne, hsub_eq]
    · -- ∀ j, ¬ IsTriConst
      intro j hconst
      rcases hconst with hall | hnone
      · have h1 := (mem_mkEulStar_inr e b z j (other1 (z j))).mp (hall (other1 (z j)))
        have h2 := (mem_mkEulStar_inr e b z j (z j)).mp (hall (z j))
        have hne : z j ≠ other1 (z j) := by unfold other1; generalize z j = c; fin_cases c <;> decide
        split_ifs at h1 h2
        · exact hne h2
        · exact h1 rfl
      · have h1 := mt (mem_mkEulStar_inr e b z j (other1 (z j))).mpr (hnone (other1 (z j)))
        have h2 := mt (mem_mkEulStar_inr e b z j (z j)).mpr (hnone (z j))
        have hne : z j ≠ other1 (z j) := by unfold other1; generalize z j = c; fin_cases c <;> decide
        split_ifs at h1 h2
        · exact h1 rfl
        · exact h2 hne
  · -- Injectivity of mkEulStar on Bool × ValidFlat
    rintro ⟨b1, z1⟩ hp1 ⟨b2, z2⟩ hp2 heq
    have hb : b1 = b2 := by
      have hmem : (Sum.inl (-1 : Fin (3 * m)) ∈ mkEulStar e b1 z1) ↔
          (Sum.inl (-1 : Fin (3 * m)) ∈ mkEulStar e b2 z2) := by rw [heq]
      rw [mem_mkEulStar_inl, mem_mkEulStar_inl, cycInd_neg_one, cycInd_neg_one] at hmem
      cases b1 <;> cases b2
      · rfl
      · exfalso; simp at hmem
      · exfalso; simp at hmem
      · rfl
    have hz : z1 = z2 := by
      funext j
      have huniq : ∀ b z (c : Fin 3),
          ((Sum.inr (j, c) ∈ mkEulStar e b z) ↔ (Sum.inr (j, c - 1) ∈ mkEulStar e b z)) ↔
            c = z j := by
        intro b z c
        rw [mem_mkEulStar_inr, mem_mkEulStar_inr]
        unfold other1
        split_ifs <;> (generalize z j = zj; fin_cases zj <;> fin_cases c <;> decide)
      have h1 := (huniq b1 z1 (z1 j)).mpr rfl
      rw [heq] at h1
      exact (huniq b2 z2 (z1 j)).mp h1
    exact Prod.ext hb hz
  · -- Surjectivity of mkEulStar onto EulStar
    intro E hE
    obtain ⟨hEul, hnc⟩ := (mem_filter.mp hE).2
    have hflat_ex : ∀ j : Fin m, ∃ c : Fin 3,
        ((Sum.inr (j, c) ∈ E) ↔ (Sum.inr (j, c - 1) ∈ E)) ∧
        (∀ a : Fin 3, a ≠ c → ¬ ((Sum.inr (j, a) ∈ E) ↔ (Sum.inr (j, a - 1) ∈ E))) := by
      intro j
      have hj := hnc j
      unfold IsTriConst at hj
      push Not at hj
      have hsub0 : (0 : Fin 3) - 1 = 2 := by decide
      by_cases h0 : Sum.inr (j, (0 : Fin 3)) ∈ E <;>
        by_cases h1 : Sum.inr (j, (1 : Fin 3)) ∈ E <;>
        by_cases h2 : Sum.inr (j, (2 : Fin 3)) ∈ E
      · exfalso; obtain ⟨a, ha⟩ := hj.1; fin_cases a <;> contradiction
      · exact ⟨1, by simp [h0, h1], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exact ⟨0, by simp [h0, h2, hsub0], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exact ⟨2, by simp [h1, h2], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exact ⟨2, by simp [h1, h2], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exact ⟨0, by simp [h0, h2, hsub0], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exact ⟨1, by simp [h0, h1], fun a ha => by fin_cases a <;> simp_all [hsub0]⟩
      · exfalso; obtain ⟨a, ha⟩ := hj.2; fin_cases a <;> contradiction
    choose z hz_flat hz_nonflat using hflat_ex
    let b : Bool := decide (Sum.inl (-1 : Fin (3 * m)) ∈ E)
    let χ : Fin (3 * m) → ZMod 2 := fun i => if Sum.inl i ∈ E then 1 else 0
    have hχ_step : ∀ v : Fin (3 * m), χ v + χ (v - 1) = if flipAt e z v then 1 else 0 := by
      intro v
      have hv := hEul v
      rw [outDeg_eq_add, inDeg_eq_add] at hv
      set j := (e.symm v).1
      set c := (e.symm v).2
      have hfl : flipAt e z v = decide (c ≠ z j) := rfl
      rw [hfl]
      change (if Sum.inl v ∈ E then (1 : ZMod 2) else 0) +
          (if Sum.inl (v - 1) ∈ E then 1 else 0) = if decide (c ≠ z j) then 1 else 0
      have hev : e.symm v = (j, c) := rfl
      rw [hev] at hv
      by_cases hc : c = z j
      · have hiff := hz_flat j
        rw [← hc] at hiff
        by_cases ha : Sum.inr (j, c) ∈ E <;>
          by_cases h1 : Sum.inl v ∈ E <;>
          by_cases h2 : Sum.inl (v - 1) ∈ E <;>
          simp_all <;> decide
      · have hniff := hz_nonflat j c hc
        by_cases ha : Sum.inr (j, c) ∈ E <;>
          by_cases hb' : Sum.inr (j, c - 1) ∈ E <;>
          by_cases h1 : Sum.inl v ∈ E <;>
          by_cases h2 : Sum.inl (v - 1) ∈ E <;>
          simp_all <;> decide
    have hχ_eq : χ = cycInd e b z := by
      apply cycInd_unique e b z χ _ hχ_step
      simp [χ, b]
    -- Show IsValidFlat e z and E = mkEulStar e b z!
    have hvalid_and_tri : IsValidFlat e z ∧ ∀ j (c : Fin 3),
        (Sum.inr (j, c) ∈ E) ↔
        (if cycInd e b z (e (j, other1 (z j))) = 0 then c = other1 (z j) else c ≠ other1 (z j)) := by
      -- First prove the triangle characterization for each j
      have htri : ∀ j : Fin m,
          (χ (e (j, other1 (z j))) + χ (e (j, other2 (z j))) = 1) ∧
          ∀ c : Fin 3, (Sum.inr (j, c) ∈ E) ↔
            (if χ (e (j, other1 (z j))) = 0 then c = other1 (z j) else c ≠ other1 (z j)) := by
        intro j
        have hv1 := hEul (e (j, other1 (z j)))
        have hv2 := hEul (e (j, other2 (z j)))
        rw [outDeg_eq_add, inDeg_eq_add] at hv1 hv2
        simp only [Equiv.symm_apply_apply] at hv1 hv2
        have hfl1 : other1 (z j) - 1 = z j := by unfold other1; generalize z j = c; fin_cases c <;> decide
        have hfl2 : other2 (z j) - 1 = other1 (z j) := by
          unfold other1 other2; generalize z j = c; fin_cases c <;> decide
        have hz_sub : z j - 1 = other2 (z j) := by
          unfold other2; generalize z j = c; fin_cases c <;> decide
        rw [hfl1] at hv1
        rw [hfl2] at hv2
        have hflat := hz_flat j
        rw [hz_sub] at hflat
        have hnf1 := hz_nonflat j (other1 (z j))
          (by unfold other1; generalize z j = c; fin_cases c <;> decide)
        rw [hfl1] at hnf1
        -- Case split on whether (j, other1 (z j)) ∈ E!
        by_cases ha1 : Sum.inr (j, other1 (z j)) ∈ E
        · have haz : Sum.inr (j, z j) ∉ E := fun h => hnf1 (by simp [ha1, h])
          have ha2 : Sum.inr (j, other2 (z j)) ∉ E := fun h => haz (hflat.mpr h)
          have hin1 : Sum.inl (e (j, other1 (z j))) ∉ E := by
            simp only [ha1, haz, ↓reduceIte] at hv1
            by_contra hc; simp only [hc, ↓reduceIte] at hv1; split_ifs at hv1 <;> omega
          have hin2 : Sum.inl (e (j, other2 (z j))) ∈ E := by
            simp only [ha1, ha2, ↓reduceIte] at hv2
            by_contra hc; simp only [hc, ↓reduceIte] at hv2; split_ifs at hv2 <;> omega
          refine ⟨by simp [χ, hin1, hin2], fun c => ?_⟩
          simp only [χ, hin1, ↓reduceIte]
          have hc_cases : c = z j ∨ c = other1 (z j) ∨ c = other2 (z j) := by
            unfold other1 other2; generalize z j = zj; fin_cases zj <;> fin_cases c <;> simp
          rcases hc_cases with rfl | rfl | rfl
          · have hne : z j ≠ other1 (z j) := by unfold other1; generalize z j = zj; fin_cases zj <;> decide
            simp [haz, hne]
          · simp [ha1]
          · have hne : other2 (z j) ≠ other1 (z j) := by
              unfold other1 other2; generalize z j = zj; fin_cases zj <;> decide
            simp [ha2, hne]
        · have haz : Sum.inr (j, z j) ∈ E := by
            by_contra h; exact hnf1 (by simp [ha1, h])
          have ha2 : Sum.inr (j, other2 (z j)) ∈ E := hflat.mp haz
          have hin1 : Sum.inl (e (j, other1 (z j))) ∈ E := by
            simp only [ha1, haz, ↓reduceIte] at hv1
            by_contra hc; simp only [hc, ↓reduceIte] at hv1; split_ifs at hv1 <;> omega
          have hin2 : Sum.inl (e (j, other2 (z j))) ∉ E := by
            simp only [ha1, ha2, ↓reduceIte] at hv2
            by_contra hc; simp only [hc, ↓reduceIte] at hv2; split_ifs at hv2 <;> omega
          refine ⟨by simp [χ, hin1, hin2], fun c => ?_⟩
          simp only [χ, hin1, ↓reduceIte, one_ne_zero]
          have hc_cases : c = z j ∨ c = other1 (z j) ∨ c = other2 (z j) := by
            unfold other1 other2; generalize z j = zj; fin_cases zj <;> fin_cases c <;> simp
          rcases hc_cases with rfl | rfl | rfl
          · have hne : z j ≠ other1 (z j) := by unfold other1; generalize z j = zj; fin_cases zj <;> decide
            simp [haz, hne]
          · simp [ha1]
          · have hne : other2 (z j) ≠ other1 (z j) := by
              unfold other1 other2; generalize z j = zj; fin_cases zj <;> decide
            simp [ha2, hne]
      refine ⟨fun j => ?_, fun j c => ?_⟩
      · have h1 := (htri j).1
        rw [hχ_eq, cycInd_pair_sum] at h1
        generalize ∑ k ∈ univ.erase j, triCross e j k (z j) (z k) = s at h1 ⊢
        fin_cases s
        · rfl
        · exact absurd h1 (by decide)
      · rw [← hχ_eq]; exact (htri j).2 c
    refine ⟨(b, z), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hvalid_and_tri.1⟩⟩, ?_⟩
    ext a
    cases a with
    | inl i =>
      rw [mem_mkEulStar_inl, ← hχ_eq]
      change (if Sum.inl i ∈ E then (1 : ZMod 2) else 0) = 1 ↔ Sum.inl i ∈ E
      split_ifs with hi <;> simp [hi]
    | inr p =>
      rcases p with ⟨j, c⟩
      rw [mem_mkEulStar_inr]
      exact (hvalid_and_tri.2 j c).symm

/-- Build an `EulAll` arc set from `(b, t)`. -/
def mkEulAllBool (b : Bool) (t : Fin m → Bool) : Arc m → Bool
  | Sum.inl _ => b
  | Sum.inr (j, _) => t j

def mkEulAll (b : Bool) (t : Fin m → Bool) : Finset (Arc m) :=
  univ.filter (fun a => mkEulAllBool b t a = true)

lemma mem_mkEulAll_inl (b : Bool) (t : Fin m → Bool) (i : Fin (3 * m)) :
    Sum.inl i ∈ mkEulAll b t ↔ b = true := by
  rw [mkEulAll, Finset.mem_filter]
  simp [mkEulAllBool]

lemma mem_mkEulAll_inr (b : Bool) (t : Fin m → Bool) (j : Fin m) (c : Fin 3) :
    Sum.inr (j, c) ∈ mkEulAll b t ↔ t j = true := by
  rw [mkEulAll, Finset.mem_filter]
  simp [mkEulAllBool]

/-- Number of Eulerian arc subsets `E` is congruent to `2 mod 4` when `0 < m`. -/
lemma card_eul_mod_four [NeZero (3 * m)] (hm : 0 < m) :
    (univ.filter (IsEulerian e)).card % 4 = 2 := by
  let Eul := univ.filter (IsEulerian e)
  let EulStar := Eul.filter (fun E => ∀ j, ¬ IsTriConst E j)
  let EulAll := Eul.filter (fun E => ∀ j, IsTriConst E j)
  let EulSome := Eul.filter (fun E => (∃ j, IsTriConst E j) ∧ (∃ j, ¬ IsTriConst E j))
  -- Partition Eul into EulStar ∪ EulAll ∪ EulSome
  have hpart : Eul.card = EulStar.card + EulAll.card + EulSome.card := by
    have hdisj1 : Disjoint EulStar EulAll := by
      rw [Finset.disjoint_left]
      intro E h1 h2
      exact (mem_filter.mp h1).2 ⟨0, hm⟩ ((mem_filter.mp h2).2 ⟨0, hm⟩)
    have hdisj2 : Disjoint (EulStar ∪ EulAll) EulSome := by
      rw [Finset.disjoint_left]
      intro E h1 h2
      obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h1 | h1
      · exact (mem_filter.mp h1).2 j1 hj1
      · exact hj2 ((mem_filter.mp h1).2 j2)
    have hunion : EulStar ∪ EulAll ∪ EulSome = Eul := by
      ext E
      simp only [EulStar, EulAll, EulSome, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hall : ∀ j, IsTriConst E j
        · exact Or.inl (Or.inr ⟨h, hall⟩)
        · by_cases hnone : ∀ j, ¬ IsTriConst E j
          · exact Or.inl (Or.inl ⟨h, hnone⟩)
          · push Not at hall hnone
            exact Or.inr ⟨h, hnone, hall⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  -- 1. EulStar.card % 4 = 2
  have hstar : EulStar.card % 4 = 2 := by
    have heq : EulStar = univ.filter (fun E : Finset (Arc m) => IsEulerian e E ∧ ∀ j, ¬ IsTriConst E j) := by
      ext E; simp [EulStar, Eul]
    rw [heq, card_eulStar_eq]
    obtain ⟨k, hk⟩ := card_validFlat_odd e
    omega
  -- 2. 4 ∣ EulAll.card (bijection with Bool × (Fin m → Bool), card = 2 * 2^m)
  have hall : 4 ∣ EulAll.card := by
    have hcard : EulAll.card = (univ : Finset (Bool × (Fin m → Bool))).card := by
      symm
      refine Finset.card_bij (fun p _ => mkEulAll p.1 p.2) ?_ ?_ ?_
      · rintro ⟨b, t⟩ _
        dsimp only
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, fun j => ?_⟩
        · rw [outDeg_eq_add, inDeg_eq_add]
          have h1 : (Sum.inr (e.symm v) : Arc m) = Sum.inr ((e.symm v).1, (e.symm v).2) := by
            rw [Prod.mk.eta]
          simp only [h1, mem_mkEulAll_inl, mem_mkEulAll_inr]
        · cases ht : t j
          · right; intro a; rw [mem_mkEulAll_inr, ht]; decide
          · left; intro a; rw [mem_mkEulAll_inr, ht]
      · rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ heq
        have hb : b1 = b2 := by
          have h1 : (Sum.inl (0 : Fin (3 * m)) ∈ mkEulAll b1 t1) ↔
              (Sum.inl (0 : Fin (3 * m)) ∈ mkEulAll b2 t2) := by rw [heq]
          rw [mem_mkEulAll_inl, mem_mkEulAll_inl] at h1
          cases b1 <;> cases b2 <;> simp_all
        have ht : t1 = t2 := by
          funext j
          have h1 : (Sum.inr (j, (0 : Fin 3)) ∈ mkEulAll b1 t1) ↔
              (Sum.inr (j, (0 : Fin 3)) ∈ mkEulAll b2 t2) := by rw [heq]
          rw [mem_mkEulAll_inr, mem_mkEulAll_inr] at h1
          cases h1' : t1 j <;> cases h2' : t2 j <;> simp_all
        exact Prod.ext hb ht
      · intro E hE
        have hEul : IsEulerian e E := (mem_filter.mp (mem_filter.mp hE).1).2
        have hc : ∀ j, IsTriConst E j := (mem_filter.mp hE).2
        have hcyc_step : ∀ v : Fin (3 * m), (Sum.inl v ∈ E) ↔ (Sum.inl (v - 1) ∈ E) := by
          intro v
          have hv := hEul v
          rw [outDeg_eq_add, inDeg_eq_add] at hv
          rcases hc (e.symm v).1 with hall_j | hnone_j
          · have h1 : Sum.inr (e.symm v) ∈ E := by
              have := hall_j (e.symm v).2; rwa [Prod.mk.eta] at this
            have h2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∈ E := hall_j _
            simp only [h1, h2, ↓reduceIte] at hv
            by_cases ha : Sum.inl v ∈ E <;> by_cases hb : Sum.inl (v - 1) ∈ E <;> simp_all
          · have h1 : Sum.inr (e.symm v) ∉ E := by
              have := hnone_j (e.symm v).2; rwa [Prod.mk.eta] at this
            have h2 : Sum.inr ((e.symm v).1, (e.symm v).2 - 1) ∉ E := hnone_j _
            simp only [h1, h2, ↓reduceIte] at hv
            by_cases ha : Sum.inl v ∈ E <;> by_cases hb : Sum.inl (v - 1) ∈ E <;> simp_all
        have hcyc_all : ∀ i : Fin (3 * m), (Sum.inl i ∈ E) ↔ (Sum.inl (0 : Fin (3 * m)) ∈ E) := by
          intro i
          induction hi : i.val using Nat.strong_induction_on generalizing i with
          | _ n ih =>
            by_cases hn : n = 0
            · have hi0 : i = 0 := Fin.ext (hi.trans hn); subst hi0; rfl
            · have hpred_val : (i - 1).val = n - 1 := by
                rw [Fin.val_sub_one_of_ne_zero (fun h => hn (by rw [← hi, h]; rfl)), hi]
              exact (hcyc_step i).trans (ih (n - 1) (by omega) (i - 1) hpred_val)
        refine ⟨(decide (Sum.inl (0 : Fin (3 * m)) ∈ E), fun j => decide (Sum.inr (j, (0 : Fin 3)) ∈ E)),
          mem_univ _, ?_⟩
        ext a
        cases a with
        | inl i =>
          rw [mem_mkEulAll_inl, decide_eq_true_eq]
          exact (hcyc_all i).symm
        | inr p =>
          rcases p with ⟨j, c⟩
          rw [mem_mkEulAll_inr, decide_eq_true_eq]
          rcases hc j with hall_j | hnone_j
          · simp [hall_j 0, hall_j c]
          · simp [hnone_j 0, hnone_j c]
    rw [hcard, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2]
    exact ⟨2 ^ (m - 1), by ring⟩
  -- 3. 4 ∣ EulSome.card via Klein-4 group (compl, flip min-const-triangle)
  have hsome : 4 ∣ EulSome.card := by
    let j0 : Finset (Arc m) → Fin m := fun E =>
      if h : (univ.filter (IsTriConst E)).Nonempty then (univ.filter (IsTriConst E)).min' h
      else ⟨0, hm⟩
    let f : Finset (Arc m) → Finset (Arc m) := fun E => Eᶜ
    let h : Finset (Arc m) → Finset (Arc m) := fun E => symmDiff E (triArcs (j0 E))
    have hj0_const : ∀ E ∈ EulSome, IsTriConst E (j0 E) := by
      intro E hE
      have hne : (univ.filter (IsTriConst E)).Nonempty := by
        obtain ⟨j, hj⟩ := (mem_filter.mp hE).2.1
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      simp only [j0, hne, ↓reduceDIte]
      exact (mem_filter.mp (Finset.min'_mem _ hne)).2
    have hj0_compl : ∀ E : Finset (Arc m), j0 Eᶜ = j0 E := by
      intro E
      have hfilt : univ.filter (IsTriConst Eᶜ) = univ.filter (IsTriConst E) := by
        ext j; simp [isTriConst_compl]
      simp only [j0, hfilt]
    have hj0_flip : ∀ E : Finset (Arc m), j0 (symmDiff E (triArcs (j0 E))) = j0 E := by
      intro E
      have hfilt : univ.filter (IsTriConst (symmDiff E (triArcs (j0 E)))) =
          univ.filter (IsTriConst E) := by
        ext j; simp [isTriConst_symmDiff_triArcs]
      simp only [j0, hfilt]
    refine four_dvd_card_of_klein_four EulSome f h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro E hE
      have hEul : IsEulerian e E := (mem_filter.mp (mem_filter.mp hE).1).2
      obtain ⟨h1, h2⟩ := (mem_filter.mp hE).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, isEulerian_compl e hEul⟩, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h1; exact ⟨j, (isTriConst_compl E j).mpr hj⟩
      · obtain ⟨j, hj⟩ := h2; exact ⟨j, by rwa [isTriConst_compl]⟩
    · intro E hE
      have hEul : IsEulerian e E := (mem_filter.mp (mem_filter.mp hE).1).2
      obtain ⟨h1, h2⟩ := (mem_filter.mp hE).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        isEulerian_symmDiff_triArcs e hEul (hj0_const E hE)⟩, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h1; exact ⟨j, (isTriConst_symmDiff_triArcs E (j0 E) j).mpr hj⟩
      · obtain ⟨j, hj⟩ := h2; exact ⟨j, by rwa [isTriConst_symmDiff_triArcs]⟩
    · intro E _; exact compl_compl E
    · intro E _
      change symmDiff (symmDiff E (triArcs (j0 E))) (triArcs (j0 (symmDiff E (triArcs (j0 E))))) = E
      rw [hj0_flip E]
      ext a
      simp only [Finset.mem_symmDiff]
      by_cases h1 : a ∈ E <;> by_cases h2 : a ∈ triArcs (j0 E) <;> simp [h1, h2]
    · intro E _
      change (symmDiff E (triArcs (j0 E)))ᶜ = symmDiff Eᶜ (triArcs (j0 Eᶜ))
      rw [hj0_compl E]
      ext a
      simp only [mem_compl, Finset.mem_symmDiff]
      by_cases h1 : a ∈ E <;> by_cases h2 : a ∈ triArcs (j0 E) <;> simp [h1, h2]
    · intro E _ heq
      change Eᶜ = E at heq
      have hmem : (Sum.inl (0 : Fin (3 * m)) ∈ Eᶜ) ↔ (Sum.inl (0 : Fin (3 * m)) ∈ E) := by rw [heq]
      rw [mem_compl] at hmem
      tauto
    · intro E _ heq
      change symmDiff E (triArcs (j0 E)) = E at heq
      have hmem : (Sum.inr (j0 E, (0 : Fin 3)) ∈ symmDiff E (triArcs (j0 E))) ↔
          (Sum.inr (j0 E, (0 : Fin 3)) ∈ E) := by rw [heq]
      have ha : Sum.inr (j0 E, (0 : Fin 3)) ∈ triArcs (j0 E) := (mem_triArcs _ _).mpr ⟨0, rfl⟩
      rw [Finset.mem_symmDiff] at hmem
      tauto
    · intro E hE heq
      change Eᶜ = symmDiff E (triArcs (j0 E)) at heq
      obtain ⟨j1, hj1⟩ := (mem_filter.mp hE).2.2
      have hjne : j1 ≠ j0 E := fun h => hj1 (h ▸ hj0_const E hE)
      have ha : Sum.inr (j1, (0 : Fin 3)) ∉ triArcs (j0 E) := by
        rw [mem_triArcs]; rintro ⟨c, hc⟩; exact hjne (Prod.mk.inj (Sum.inr.inj hc)).1
      have hmem : (Sum.inr (j1, (0 : Fin 3)) ∈ Eᶜ) ↔
          (Sum.inr (j1, (0 : Fin 3)) ∈ symmDiff E (triArcs (j0 E))) := by rw [heq]
      rw [mem_compl, Finset.mem_symmDiff] at hmem
      tauto
  change Eul.card % 4 = 2
  omega

/-- Finite-difference weights `w 0 = 1, w 1 = -2, w 2 = 1` in `ℤ`. -/
def fdWeight (c : Fin 3) : ℤ :=
  if c = 1 then -2 else 1

lemma sum_fdWeight_pow (k : ℕ) (hk : k ≤ 2) :
    ∑ c : Fin 3, fdWeight c * (c.val : ℤ) ^ k = if k = 2 then 2 else 0 := by
  have h1 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> decide

/-- **Fleischner–Stiebitz Theorem (1992):**
If `0 < m` and the vertices of a `3m`-cycle are partitioned into `m` vertex-disjoint
triangles `e (j, 0), e (j, 1), e (j, 2)`, then there exists a 3-coloring
`col : Fin (3 * m) → Fin 3` that is proper on the cycle AND proper on every triangle. -/
theorem fleischner_stiebitz {m : ℕ} [NeZero (3 * m)] (hm : 0 < m)
    (e : Fin m × Fin 3 ≃ Fin (3 * m)) :
    ∃ col : Fin (3 * m) → Fin 3,
      (∀ i : Fin (3 * m), col i ≠ col (i + 1)) ∧
      (∀ j : Fin m, ∀ a b : Fin 3, a ≠ b → col (e (j, a)) ≠ col (e (j, b))) := by
  let Eul := univ.filter (IsEulerian e)
  -- Step 1: ∑ E ∈ Eul, (-1)^|E| ≠ 0 (since it is ≡ 2 mod 4)
  have hsum_ne : (∑ E ∈ Eul, (-1 : ℤ) ^ E.card) ≠ 0 := by
    have hmod : (∑ E ∈ Eul, (-1 : ℤ) ^ E.card) % 4 = (Eul.card : ℤ) % 4 := by
      refine sum_mod_four_of_involution Eul (fun E => Eᶜ) (fun E => (-1 : ℤ) ^ E.card) ?_ ?_ ?_ ?_
      · intro E hE
        exact mem_filter.mpr ⟨mem_univ _, isEulerian_compl e (mem_filter.mp hE).2⟩
      · intro E _; simp
      · intro E _ heq
        have : (Sum.inl (0 : Fin (3 * m)) ∈ Eᶜ) ↔ (Sum.inl (0 : Fin (3 * m)) ∈ E) := by rw [heq]
        simp only [mem_compl] at this; tauto
      · intro E _
        have htot : Fintype.card (Arc m) = 6 * m := by
          simp only [Arc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
        have hc : Eᶜ.card + E.card = 6 * m := by
          rw [card_compl, htot]
          have hle : E.card ≤ 6 * m := htot ▸ card_le_univ E
          omega
        have hpow : (-1 : ℤ) ^ Eᶜ.card = (-1 : ℤ) ^ E.card := by
          rcases Nat.even_or_odd E.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hce : Even Eᶜ.card := ⟨3 * m - k, by omega⟩
            rw [Even.neg_one_pow ⟨k, hk⟩, Even.neg_one_pow hce]
          · have hco : Odd Eᶜ.card := ⟨3 * m - k - 1, by omega⟩
            rw [Odd.neg_one_pow ⟨k, hk⟩, Odd.neg_one_pow hco]
        rw [hpow]
        rcases Nat.even_or_odd E.card with he | ho
        · rw [he.neg_one_pow]; decide
        · rw [ho.neg_one_pow]; decide
    have h2 : Eul.card % 4 = 2 := card_eul_mod_four e hm
    intro h0
    rw [h0] at hmod
    omega
  -- Step 2: Finite-difference Alon-Tarsi identity in ℤ!
  let P (x : Fin (3 * m) → Fin 3) : ℤ :=
    ∏ a : Arc m, ((x (arcSrc e a)).val - (x (arcTgt e a)).val : ℤ)
  have hAT : (∑ x : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (x v)) * P x) =
      (2 : ℤ) ^ (3 * m) * ∑ E ∈ Eul, (-1 : ℤ) ^ E.card := by
    have hP : ∀ x : Fin (3 * m) → Fin 3,
        P x = ∑ E : Finset (Arc m), (-1 : ℤ) ^ E.card *
          ∏ v : Fin (3 * m), ((x v).val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v)) := by
      intro x
      unfold P
      have hsub : ∀ a : Arc m, ((x (arcSrc e a)).val - (x (arcTgt e a)).val : ℤ) =
          (-(x (arcTgt e a)).val : ℤ) + ((x (arcSrc e a)).val : ℤ) := fun a => by ring
      simp_rw [hsub]
      rw [Finset.prod_add]
      rw [show (univ : Finset (Arc m)).powerset = univ by ext s; simp]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hneg : (∏ a ∈ E, (-(x (arcTgt e a)).val : ℤ)) =
          (-1 : ℤ) ^ E.card * ∏ a ∈ E, ((x (arcTgt e a)).val : ℤ) := by
        have : ∀ a : Arc m, (-(x (arcTgt e a)).val : ℤ) = (-1) * ((x (arcTgt e a)).val : ℤ) :=
          fun a => by ring
        simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hneg, mul_assoc]
      congr 1
      have h1 : (∏ a ∈ E, ((x (arcTgt e a)).val : ℤ)) =
          ∏ v : Fin (3 * m), ((x v).val : ℤ) ^ inDeg e E v := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := arcTgt e) (t := univ) (fun _ _ => mem_univ _)]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [Finset.prod_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]), Finset.prod_const]
        rfl
      have h2 : (∏ a ∈ univ \ E, ((x (arcSrc e a)).val : ℤ)) =
          ∏ v : Fin (3 * m), ((x v).val : ℤ) ^ (2 - outDeg e E v) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := arcSrc e) (t := univ) (fun _ _ => mem_univ _)]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [Finset.prod_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]), Finset.prod_const]
        congr 1
        have hcomp : univ \ E = Eᶜ := by
          ext a
          rw [mem_sdiff, mem_compl]
          exact ⟨fun h => h.2, fun h => ⟨mem_univ a, h⟩⟩
        rw [hcomp]
        exact outDeg_compl e E v
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => (pow_add _ _ _).symm
    simp_rw [hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hE_term : ∀ E : Finset (Arc m),
        (∑ x : Fin (3 * m) → Fin 3,
          (∏ v : Fin (3 * m), fdWeight (x v)) *
            ((-1 : ℤ) ^ E.card *
              ∏ v : Fin (3 * m), ((x v).val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v)))) =
        if IsEulerian e E then (2 : ℤ) ^ (3 * m) * (-1 : ℤ) ^ E.card else 0 := by
      intro E
      have hpull : ∀ x : Fin (3 * m) → Fin 3,
          (∏ v : Fin (3 * m), fdWeight (x v)) *
            ((-1 : ℤ) ^ E.card *
              ∏ v : Fin (3 * m), ((x v).val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v))) =
          (-1 : ℤ) ^ E.card *
            ∏ v : Fin (3 * m), (fdWeight (x v) * ((x v).val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v))) := by
        intro x
        rw [← mul_assoc, mul_comm (∏ v, fdWeight (x v)), mul_assoc, ← Finset.prod_mul_distrib]
      simp_rw [hpull]
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun v (c : Fin 3) => fdWeight c * (c.val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v)))]
      by_cases hEul : IsEulerian e E
      · simp only [hEul, ↓reduceIte]
        have hexp : ∀ v : Fin (3 * m), inDeg e E v + (2 - outDeg e E v) = 2 := by
          intro v; have := hEul v; have := outDeg_le_two e E v; omega
        simp_rw [hexp]
        have h2 : (∑ c : Fin 3, fdWeight c * (c.val : ℤ) ^ 2) = 2 := by
          rw [sum_fdWeight_pow 2 le_rfl]; rfl
        simp_rw [h2, Finset.prod_const, card_univ, Fintype.card_fin]
        ring
      · simp only [hEul, ↓reduceIte]
        have hsum_exp : ∑ v : Fin (3 * m), (inDeg e E v + (2 - outDeg e E v)) =
            ∑ _v : Fin (3 * m), 2 := by
          rw [Finset.sum_add_distrib, sum_inDeg]
          have hsub_sum : ∑ v : Fin (3 * m), (2 - outDeg e E v) +
              ∑ v : Fin (3 * m), outDeg e E v = ∑ _v : Fin (3 * m), 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            have := outDeg_le_two e E v; omega
          rw [sum_outDeg] at hsub_sum
          omega
        have hex_lt : ∃ v : Fin (3 * m), inDeg e E v + (2 - outDeg e E v) < 2 := by
          by_contra hall
          push Not at hall
          have hall_eq : ∀ v : Fin (3 * m), inDeg e E v + (2 - outDeg e E v) = 2 := by
            intro v
            by_contra hne
            have hgt : 2 < inDeg e E v + (2 - outDeg e E v) := by
              have := hall v; omega
            have hlt_sum : ∑ _u : Fin (3 * m), 2 <
                ∑ u : Fin (3 * m), (inDeg e E u + (2 - outDeg e E u)) :=
              Finset.sum_lt_sum (fun u _ => hall u) ⟨v, mem_univ v, hgt⟩
            omega
          apply hEul
          intro v
          have := hall_eq v
          have := outDeg_le_two e E v
          omega
        obtain ⟨v, hv⟩ := hex_lt
        have hzero : (∑ c : Fin 3, fdWeight c * (c.val : ℤ) ^ (inDeg e E v + (2 - outDeg e E v))) = 0 := by
          have := sum_fdWeight_pow (inDeg e E v + (2 - outDeg e E v)) (by omega)
          simp only [show inDeg e E v + (2 - outDeg e E v) ≠ 2 by omega, ↓reduceIte] at this
          exact this
        rw [Finset.prod_eq_zero (mem_univ v) hzero, mul_zero]
    simp_rw [hE_term]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Step 3: Conclude there exists col with P col ≠ 0!
  have hAT_ne : (∑ x : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (x v)) * P x) ≠ 0 := by
    rw [hAT]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hsum_ne
  obtain ⟨col, _, hcol_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAT_ne
  have hP_ne : P col ≠ 0 := fun h => hcol_ne (by simp [h])
  have harc_ne : ∀ a : Arc m, col (arcSrc e a) ≠ col (arcTgt e a) := by
    intro a heq
    apply hP_ne
    exact Finset.prod_eq_zero (mem_univ a) (by simp [heq])
  refine ⟨col, fun i => harc_ne (Sum.inl i), fun j a b hab => ?_⟩
  have h01 : col (e (j, 0)) ≠ col (e (j, 1)) := harc_ne (Sum.inr (j, 0))
  have h12 : col (e (j, 1)) ≠ col (e (j, 2)) := harc_ne (Sum.inr (j, 1))
  have h20 : col (e (j, 2)) ≠ col (e (j, 0)) := harc_ne (Sum.inr (j, 2))
  fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
  · contradiction
  · exact h01
  · exact h20.symm
  · exact h01.symm
  · contradiction
  · exact h12
  · exact h20
  · exact h12.symm
  · contradiction

end EulerianAndAlonTarsi

end FleischnerStiebitz

namespace ThomasonLollipop

open Finset SimpleGraph

section EdgeCounting

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The `i`-th cycle edge `s(cyc i, cyc (i + 1))`. -/
def cycEdge {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) (i : Fin n) : Sym2 W :=
  s(cyc i, cyc (i + 1))

/-- The set of all edges of the cycle `cyc`. -/
def cycEdges {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) : Finset (Sym2 W) :=
  univ.image (cycEdge cyc)

/-- The `k`-th edge of the path `p : Fin n ≃ W`. -/
def pathEdge {n : ℕ} (p : Fin n ≃ W) (k : Fin (n - 1)) : Sym2 W :=
  s(p ⟨k.val, by omega⟩, p ⟨k.val + 1, by omega⟩)

lemma fin_val_one_of_gt {n : ℕ} [NeZero n] (hn : 1 < n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt hn

omit [Fintype W] [DecidableEq W] in
lemma cycEdge_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ W) :
    Function.Injective (cycEdge cyc) := by
  intro i j hij
  unfold cycEdge at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact cyc.injective h1
  · exfalso
    have hi : i = j + 1 := cyc.injective h1
    have hj : i + 1 = j := cyc.injective h2
    have h2' : (j + 1) + 1 = j := by rw [← hi, hj]
    have h1val : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
    have hmod := congrArg Fin.val h2'
    simp only [Fin.val_add, h1val, Nat.mod_add_mod] at hmod
    have hjlt := j.isLt
    by_cases hlt : j.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

omit [Fintype W] [DecidableEq W] in
lemma pathEdge_injective {n : ℕ} (p : Fin n ≃ W) :
    Function.Injective (pathEdge p) := by
  intro a b hab
  unfold pathEdge at hab
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val (p.injective h1)
    exact Fin.ext this
  · exfalso
    have h1' := congrArg Fin.val (p.injective h1)
    have h2' := congrArg Fin.val (p.injective h2)
    dsimp at h1' h2'
    omega

/-- Number of cycle edges with both endpoints outside an independent set `I`. -/
lemma card_cyc_outside_I {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ W) (I : Finset W)
    (hI_indep : ∀ i : Fin n, ¬ (cyc i ∈ I ∧ cyc (i + 1) ∈ I)) :
    2 * I.card ≤ n ∧
    ((univ.filter (fun i : Fin n => cyc i ∉ I ∧ cyc (i + 1) ∉ I)).image (cycEdge cyc)).card =
      n - 2 * I.card := by
  set A := univ.filter (fun i : Fin n => cyc i ∈ I)
  set B := univ.filter (fun i : Fin n => cyc (i + 1) ∈ I)
  set C := univ.filter (fun i : Fin n => cyc i ∉ I ∧ cyc (i + 1) ∉ I)
  have hA : A.card = I.card := by
    refine Finset.card_bij (fun i _ => cyc i) (fun i hi => (mem_filter.mp hi).2)
      (fun a _ b _ h => cyc.injective h) ?_
    intro w hw
    exact ⟨cyc.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩, by simp⟩
  have hB : B.card = I.card := by
    refine Finset.card_bij (fun i _ => cyc (i + 1)) (fun i hi => (mem_filter.mp hi).2)
      (fun a _ b _ h => add_right_cancel (cyc.injective h)) ?_
    intro w hw
    exact ⟨cyc.symm w - 1, mem_filter.mpr ⟨mem_univ _, by simp [hw]⟩, by simp⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact hI_indep i ⟨(mem_filter.mp hiA).2, (mem_filter.mp hiB).2⟩
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro i hiAB hiC
    have hC := (mem_filter.mp hiC).2
    rcases mem_union.mp hiAB with hiA | hiB
    · exact hC.1 (mem_filter.mp hiA).2
    · exact hC.2 (mem_filter.mp hiB).2
  have hunion : (A ∪ B) ∪ C = univ := by
    ext i
    simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : cyc i ∈ I
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : cyc (i + 1) ∈ I
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hsum : A.card + B.card + C.card = n := by
    have h1 := Finset.card_union_of_disjoint hABC
    have h2 := Finset.card_union_of_disjoint hAB
    rw [hunion, card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.card_image_of_injective _ (cycEdge_injective hn cyc)]
  change 2 * I.card ≤ n ∧ C.card = n - 2 * I.card
  omega

/-- Every Hamiltonian path in `H` starting in `I` must end outside `I` when `I` is independent
and all edges of `H` outside `I` belong to `cyc`. -/
lemma hamPath_endpoint_not_mem_I {n : ℕ} [NeZero n] (hn : 3 ≤ n) (H : SimpleGraph W)
    (cyc : Fin n ≃ W) (I : Finset W)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    (hcyc_adj : ∀ i : Fin n, H.Adj (cyc i) (cyc (i + 1)))
    (hout_sub : ∀ u v : W, u ∉ I → v ∉ I → H.Adj u v → s(u, v) ∈ cycEdges cyc)
    (p : Fin n ≃ W)
    (hp_adj : ∀ k : Fin (n - 1), H.Adj (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩))
    (hp0 : p ⟨0, by omega⟩ ∈ I) :
    p ⟨n - 1, by omega⟩ ∉ I := by
  intro hpend
  set A := univ.filter (fun k : Fin (n - 1) => p ⟨k.val, by omega⟩ ∈ I)
  set B := univ.filter (fun k : Fin (n - 1) => p ⟨k.val + 1, by omega⟩ ∈ I)
  set C := univ.filter (fun k : Fin (n - 1) => p ⟨k.val, by omega⟩ ∉ I ∧ p ⟨k.val + 1, by omega⟩ ∉ I)
  have hA : A.card + 1 = I.card := by
    have hcard : A.card = (I.erase (p ⟨n - 1, by omega⟩)).card := by
      refine Finset.card_bij (fun k _ => p ⟨k.val, by omega⟩) ?_ ?_ ?_
      · intro k hk
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hk).2⟩
        intro h
        have := congrArg Fin.val (p.injective h)
        dsimp at this
        omega
      · intro a _ b _ h
        have := congrArg Fin.val (p.injective h)
        exact Fin.ext this
      · intro w hw
        have hne : w ≠ p ⟨n - 1, by omega⟩ := (mem_erase.mp hw).1
        have hwI : w ∈ I := (mem_erase.mp hw).2
        have hlt : (p.symm w).val < n - 1 := by
          have hne_idx : p.symm w ≠ ⟨n - 1, by omega⟩ := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
          have hne_val : (p.symm w).val ≠ n - 1 := fun h => hne_idx (Fin.ext h)
          omega
        refine ⟨⟨(p.symm w).val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa using hwI
        · simp
    rw [hcard, card_erase_add_one hpend]
  have hB : B.card + 1 = I.card := by
    have hcard : B.card = (I.erase (p ⟨0, by omega⟩)).card := by
      refine Finset.card_bij (fun k _ => p ⟨k.val + 1, by omega⟩) ?_ ?_ ?_
      · intro k hk
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hk).2⟩
        intro h
        have := congrArg Fin.val (p.injective h)
        dsimp at this
        omega
      · intro a _ b _ h
        have := congrArg Fin.val (p.injective h)
        dsimp at this
        exact Fin.ext (by omega)
      · intro w hw
        have hne : w ≠ p ⟨0, by omega⟩ := (mem_erase.mp hw).1
        have hwI : w ∈ I := (mem_erase.mp hw).2
        have hpos : 0 < (p.symm w).val := by
          have hne_idx : p.symm w ≠ ⟨0, by omega⟩ := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
          have hne_val : (p.symm w).val ≠ 0 := fun h => hne_idx (Fin.ext h)
          omega
        refine ⟨⟨(p.symm w).val - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have heq : (⟨(p.symm w).val - 1 + 1, by omega⟩ : Fin n) = p.symm w :=
            Fin.ext (by dsimp; omega)
          rw [heq, Equiv.apply_symm_apply]; exact hwI
        · have heq : (⟨(p.symm w).val - 1 + 1, by omega⟩ : Fin n) = p.symm w :=
            Fin.ext (by dsimp; omega)
          rw [heq, Equiv.apply_symm_apply]
    rw [hcard, card_erase_add_one hp0]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact hI_indep _ (mem_filter.mp hkA).2 _ (mem_filter.mp hkB).2 (hp_adj k)
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro k hkAB hkC
    have hC := (mem_filter.mp hkC).2
    rcases mem_union.mp hkAB with hkA | hkB
    · exact hC.1 (mem_filter.mp hkA).2
    · exact hC.2 (mem_filter.mp hkB).2
  have hunion : (A ∪ B) ∪ C = univ := by
    ext k
    simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : p ⟨k.val, by omega⟩ ∈ I
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p ⟨k.val + 1, by omega⟩ ∈ I
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hsum : A.card + B.card + C.card = n - 1 := by
    have h1 := Finset.card_union_of_disjoint hABC
    have h2 := Finset.card_union_of_disjoint hAB
    rw [hunion, card_univ, Fintype.card_fin] at h1
    omega
  set CycOut := (univ.filter (fun i : Fin n => cyc i ∉ I ∧ cyc (i + 1) ∉ I)).image (cycEdge cyc)
  have hsub : C.image (pathEdge p) ⊆ CycOut := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    obtain ⟨hu, hv⟩ := (mem_filter.mp hk).2
    have hmem_cyc : pathEdge p k ∈ cycEdges cyc := hout_sub _ _ hu hv (hp_adj k)
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem_cyc
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hi⟩
    rw [cycEdge, pathEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
    · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩
  have hle : C.card ≤ CycOut.card := by
    rw [← Finset.card_image_of_injective C (pathEdge_injective p)]
    exact Finset.card_le_card hsub
  have hcyc_out := card_cyc_outside_I hn cyc I (fun i ⟨h1, h2⟩ => hI_indep _ h1 _ h2 (hcyc_adj i))
  have hco_card : CycOut.card = n - 2 * I.card := hcyc_out.2
  have h2I : 2 * I.card ≤ n := hcyc_out.1
  omega

/-- Every Hamiltonian cycle `cyc'` of `H` contains ALL edges of `cyc` inside `W \ I`! -/
lemma hamCycle_contains_all_outside_I_edges {n : ℕ} [NeZero n] (hn : 3 ≤ n) (H : SimpleGraph W)
    (cyc cyc' : Fin n ≃ W) (I : Finset W)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    (hcyc_adj : ∀ i : Fin n, H.Adj (cyc i) (cyc (i + 1)))
    (hcyc'_adj : ∀ i : Fin n, H.Adj (cyc' i) (cyc' (i + 1)))
    (hout_sub : ∀ u v : W, u ∉ I → v ∉ I → H.Adj u v → s(u, v) ∈ cycEdges cyc) :
    ∀ i : Fin n, cyc i ∉ I → cyc (i + 1) ∉ I → cycEdge cyc i ∈ cycEdges cyc' := by
  set CycOut := (univ.filter (fun i : Fin n => cyc i ∉ I ∧ cyc (i + 1) ∉ I)).image (cycEdge cyc)
  set CycOut' := (univ.filter (fun i : Fin n => cyc' i ∉ I ∧ cyc' (i + 1) ∉ I)).image (cycEdge cyc')
  have hsub : CycOut' ⊆ CycOut := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    obtain ⟨hu, hv⟩ := (mem_filter.mp hj).2
    have hmem : cycEdge cyc' j ∈ cycEdges cyc := hout_sub _ _ hu hv (hcyc'_adj j)
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hi⟩
    rw [cycEdge, cycEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
    · exact ⟨h1.symm ▸ hv, h2.symm ▸ hu⟩
  have h1 : CycOut.card = n - 2 * I.card :=
    (card_cyc_outside_I hn cyc I (fun i ⟨a, b⟩ => hI_indep _ a _ b (hcyc_adj i))).2
  have h2 : CycOut'.card = n - 2 * I.card :=
    (card_cyc_outside_I hn cyc' I (fun i ⟨a, b⟩ => hI_indep _ a _ b (hcyc'_adj i))).2
  have heq : CycOut' = CycOut := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro i hu hv
  have hmem : cycEdge cyc i ∈ CycOut' := by
    rw [heq]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hu, hv⟩)
  obtain ⟨j, _, hj⟩ := mem_image.mp hmem
  exact mem_image.mpr ⟨j, mem_univ _, hj⟩

/-- If `cyc' 0 = cyc 0`, `cyc' 1 = cyc 1`, and `cyc' ≠ cyc`, then `cyc'` uses an edge not in `cyc`. -/
lemma hamCycle_ne_has_new_edge {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc cyc' : Fin n ≃ W)
    (h0 : cyc' 0 = cyc 0)
    (h1 : cyc' 1 = cyc 1)
    (hne : cyc' ≠ cyc) :
    ∃ i : Fin n, cycEdge cyc' i ∉ cycEdges cyc := by
  by_contra hall
  push Not at hall
  have h1val : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
  have heq_all : ∀ k (hk : k < n), cyc' ⟨k, hk⟩ = cyc ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact h0
      · by_cases hk1 : k = 1
        · subst hk1
          have : (⟨1, hk⟩ : Fin n) = 1 := Fin.ext h1val.symm
          rw [this]; exact h1
        · have hkm1 : cyc' ⟨k - 1, by omega⟩ = cyc ⟨k - 1, by omega⟩ := ih (k - 1) (by omega) (by omega)
          have hkm2 : cyc' ⟨k - 2, by omega⟩ = cyc ⟨k - 2, by omega⟩ := ih (k - 2) (by omega) (by omega)
          have hedge := hall ⟨k - 1, by omega⟩
          have hstep : (⟨k - 1, by omega⟩ : Fin n) + 1 = ⟨k, hk⟩ := by
            ext; simp [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : k - 1 + 1 < n)]; omega
          obtain ⟨j, _, hj⟩ := mem_image.mp hedge
          rw [cycEdge, cycEdge, hstep, hkm1, Sym2.eq_iff] at hj
          have hstep_prev : (⟨k - 2, by omega⟩ : Fin n) + 1 = ⟨k - 1, by omega⟩ := by
            ext; simp [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : k - 2 + 1 < n)]; omega
          rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
          · have hjeq : j = ⟨k - 1, by omega⟩ := cyc.injective hj1
            rw [← hj2, hjeq, hstep]
          · exfalso
            have hj2' : j + 1 = ⟨k - 1, by omega⟩ := cyc.injective hj2
            have hjeq : j = ⟨k - 2, by omega⟩ := add_right_cancel (hj2'.trans hstep_prev.symm)
            rw [hjeq, ← hkm2] at hj1
            have := congrArg Fin.val (cyc'.injective hj1)
            dsimp at this
            omega
  exact hne (Equiv.ext fun i => heq_all i.val i.isLt)

end EdgeCounting

section Lollipop

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Reverses the tail `(i + 1) .. (n - 1)` of `Fin n`, keeping `0 .. i` fixed. -/
def revIdx {n : ℕ} (i j : Fin n) : Fin n :=
  if h : j.val ≤ i.val then j
  else ⟨n + i.val - j.val, by omega⟩

lemma revIdx_involutive {n : ℕ} (i j : Fin n) : revIdx i (revIdx i j) = j := by
  unfold revIdx
  by_cases h1 : j.val ≤ i.val
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬ (⟨n + i.val - j.val, by omega⟩ : Fin n).val ≤ i.val := by dsimp; omega
    simp only [h2, ↓reduceDIte]
    ext; dsimp; omega

def revEquiv {n : ℕ} (i : Fin n) : Fin n ≃ Fin n :=
  ⟨revIdx i, revIdx i, revIdx_involutive i, revIdx_involutive i⟩

/-- Flip a bijection `p : Fin n ≃ W` by reversing its tail after index `i`. -/
def flipPath {n : ℕ} (p : Fin n ≃ W) (i : Fin n) : Fin n ≃ W :=
  (revEquiv i).trans p

omit [Fintype W] [DecidableEq W] in
lemma flipPath_involutive {n : ℕ} (p : Fin n ≃ W) (i : Fin n) :
    flipPath (flipPath p i) i = p := by
  ext j
  simp [flipPath, revEquiv, revIdx_involutive]

omit [Fintype W] [DecidableEq W] in
lemma flipPath_last {n : ℕ} (hn : 1 ≤ n) (p : Fin n ≃ W) (i : Fin n) (hi : i.val + 1 < n) :
    flipPath p i ⟨n - 1, by omega⟩ = p ⟨i.val + 1, hi⟩ := by
  simp only [flipPath, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk, revIdx]
  split_ifs with h
  · exfalso; omega
  · congr 1; ext; dsimp; omega

omit [Fintype W] [DecidableEq W] in
lemma flipPath_le {n : ℕ} (p : Fin n ≃ W) (i j : Fin n) (hj : j.val ≤ i.val) :
    flipPath p i j = p j := by
  simp [flipPath, revEquiv, revIdx, hj]

/-- **Thomason's Lollipop Theorem for `I`-independent odd-outside graphs:**
If `H` has a Hamiltonian cycle `cyc`, `I` is independent in `H`, every vertex outside `I`
has odd degree in `H`, every edge of `H` inside `W \ I` belongs to `cyc`, and `cyc 0 ∈ I`,
then there is a second Hamiltonian cycle `cyc' ≠ cyc` sharing `cyc' 0 = cyc 0` and `cyc' 1 = cyc 1`. -/
theorem exists_second_hamCycle_of_indep_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (H : SimpleGraph W)
    [DecidableRel H.Adj] (cyc : Fin n ≃ W) (I : Finset W)
    (hcyc_adj : ∀ i : Fin n, H.Adj (cyc i) (cyc (i + 1)))
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    (hodd : ∀ v : W, v ∉ I → Odd (H.degree v))
    (hout_sub : ∀ u v : W, u ∉ I → v ∉ I → H.Adj u v → s(u, v) ∈ cycEdges cyc)
    (h0 : cyc 0 ∈ I) :
    ∃ cyc' : Fin n ≃ W,
      cyc' 0 = cyc 0 ∧ cyc' 1 = cyc 1 ∧ cyc' ≠ cyc ∧
      (∀ i : Fin n, H.Adj (cyc' i) (cyc' (i + 1))) := by
  classical
  have h1val : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
  have h0_eq : (0 : Fin n) = ⟨0, by omega⟩ := rfl
  have h1_eq : (1 : Fin n) = ⟨1, by omega⟩ := Fin.ext h1val
  let IsPath (p : Fin n ≃ W) : Prop :=
    p 0 = cyc 0 ∧ p 1 = cyc 1 ∧
    ∀ k : Fin (n - 1), H.Adj (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩)
  let P := {p : Fin n ≃ W // IsPath p}
  have : Finite (Fin n ≃ W) :=
    Finite.of_injective (fun (e : Fin n ≃ W) => (e : Fin n → W)) DFunLike.coe_injective
  have : Fintype P := Fintype.ofFinite P
  have : DecidableEq P := Classical.decEq P
  have hflip_valid : ∀ (p : P) (i : Fin n),
      1 ≤ i.val → i.val + 2 < n → H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 i) →
      IsPath (flipPath p.1 i) := by
    intro p i hi1 hi2 hadj
    refine ⟨?_, ?_, ?_⟩
    · rw [h0_eq, flipPath_le p.1 i ⟨0, by omega⟩ (by dsimp; omega), ← h0_eq]; exact p.2.1
    · rw [h1_eq, flipPath_le p.1 i ⟨1, by omega⟩ (by dsimp; omega), ← h1_eq]; exact p.2.2.1
    · intro k
      by_cases hk1 : k.val + 1 ≤ i.val
      · rw [flipPath_le p.1 i ⟨k.val, by omega⟩ (by dsimp; omega),
            flipPath_le p.1 i ⟨k.val + 1, by omega⟩ (by dsimp; omega)]
        exact p.2.2.2 k
      · by_cases hk2 : k.val = i.val
        · have heq1 : (⟨k.val, by omega⟩ : Fin n) = i := Fin.ext hk2
          have hfl1 : flipPath p.1 i ⟨k.val, by omega⟩ = p.1 i := by
            rw [heq1, flipPath_le p.1 i i le_rfl]
          have hfl2 : flipPath p.1 i ⟨k.val + 1, by omega⟩ = p.1 ⟨n - 1, by omega⟩ := by
            simp only [flipPath, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk, revIdx]
            have hnot : ¬ (⟨k.val + 1, by omega⟩ : Fin n).val ≤ i.val := by dsimp; omega
            rw [dif_neg hnot]
            congr 1; ext; dsimp; omega
          rw [hfl1, hfl2]
          exact hadj.symm
        · have hgt : i.val < k.val := by omega
          have hfl1 : flipPath p.1 i ⟨k.val, by omega⟩ = p.1 ⟨n + i.val - k.val, by omega⟩ := by
            simp only [flipPath, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk, revIdx]
            have hnot : ¬ (⟨k.val, by omega⟩ : Fin n).val ≤ i.val := by dsimp; omega
            rw [dif_neg hnot]
          have hfl2 : flipPath p.1 i ⟨k.val + 1, by omega⟩ =
              p.1 ⟨n + i.val - (k.val + 1), by omega⟩ := by
            simp only [flipPath, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk, revIdx]
            have hnot : ¬ (⟨k.val + 1, by omega⟩ : Fin n).val ≤ i.val := by dsimp; omega
            rw [dif_neg hnot]
          rw [hfl1, hfl2]
          have hstep := p.2.2.2 ⟨n + i.val - (k.val + 1), by omega⟩
          have heq : (⟨n + i.val - (k.val + 1) + 1, by omega⟩ : Fin n) =
              ⟨n + i.val - k.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hstep
          exact hstep.symm
  let L : SimpleGraph P :=
    { Adj := fun p q => ∃ i : Fin n, 1 ≤ i.val ∧ i.val + 2 < n ∧
        H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 i) ∧ q.1 = flipPath p.1 i
      symm := ⟨by
        rintro p q ⟨i, hi1, hi2, hadj, hq⟩
        refine ⟨i, hi1, hi2, ?_, ?_⟩
        · rw [hq, flipPath_last (by omega) p.1 i (by omega), flipPath_le p.1 i i le_rfl]
          exact (p.2.2.2 ⟨i.val, by omega⟩).symm
        · rw [hq, flipPath_involutive]⟩
      loopless := ⟨by
        rintro p ⟨i, _, hi2, _, heq⟩
        have hlast := congrArg (fun f : Fin n ≃ W => f ⟨n - 1, by omega⟩) heq
        rw [flipPath_last (by omega) p.1 i (by omega)] at hlast
        have := congrArg Fin.val (p.1.injective hlast)
        dsimp at this
        omega⟩ }
  have hdeg_parity : ∀ p : P, Odd (L.degree p) ↔ H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 0) := by
    intro p
    let S : Finset (Fin n) := univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val + 2 < n ∧ H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 i)
    have hLdeg : L.degree p = S.card := by
      rw [SimpleGraph.degree]
      symm
      refine Finset.card_bij
        (fun i hi => ⟨flipPath p.1 i, hflip_valid p i (mem_filter.mp hi).2.1
          (mem_filter.mp hi).2.2.1 (mem_filter.mp hi).2.2.2⟩) ?_ ?_ ?_
      · intro i hi
        have hhi := (mem_filter.mp hi).2
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨i, hhi.1, hhi.2.1, hhi.2.2, rfl⟩
      · intro i1 hi1 i2 hi2 heq
        have hfn : flipPath p.1 i1 = flipPath p.1 i2 := congrArg Subtype.val heq
        have hlast := congrArg (fun f : Fin n ≃ W => f ⟨n - 1, by omega⟩) hfn
        rw [flipPath_last (by omega) p.1 i1 (by have := (mem_filter.mp hi1).2.2.1; omega),
            flipPath_last (by omega) p.1 i2 (by have := (mem_filter.mp hi2).2.2.1; omega)] at hlast
        have := congrArg Fin.val (p.1.injective hlast)
        dsimp at this
        exact Fin.ext (by omega)
      · intro q hq
        rw [SimpleGraph.mem_neighborFinset] at hq
        obtain ⟨i, hi1, hi2, hadj, hqeq⟩ := hq
        refine ⟨i, mem_filter.mpr ⟨mem_univ _, hi1, hi2, hadj⟩, Subtype.ext hqeq.symm⟩
    let N : Finset (Fin n) := univ.filter fun i : Fin n => H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 i)
    have hHdeg : H.degree (p.1 ⟨n - 1, by omega⟩) = N.card := by
      rw [SimpleGraph.degree]
      symm
      refine Finset.card_bij (fun i _ => p.1 i)
        (fun i hi => by rw [SimpleGraph.mem_neighborFinset]; exact (mem_filter.mp hi).2)
        (fun a _ b _ h => p.1.injective h) ?_
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨p.1.symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      simpa using hw
    have hnm2 : (⟨n - 2, by omega⟩ : Fin n) ∈ N := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hstep := p.2.2.2 ⟨n - 2, by omega⟩
      have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hstep
      exact hstep.symm
    have hS_eq : S = (N.erase ⟨n - 2, by omega⟩).erase 0 := by
      ext i
      simp only [S, N, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hi1, hi2, hadj⟩
        refine ⟨fun h => by rw [h] at hi1; exact absurd hi1 (by rw [h0_eq]; dsimp; omega),
          fun h => by have := congrArg Fin.val h; dsimp at this; omega, hadj⟩
      · rintro ⟨h0ne, hnm2ne, hadj⟩
        have hnm1ne : i ≠ ⟨n - 1, by omega⟩ := fun h => by
          rw [h] at hadj; exact H.ne_of_adj hadj rfl
        have hval0 : i.val ≠ 0 := fun h => h0ne (Fin.ext h)
        have hval2 : i.val ≠ n - 2 := fun h => hnm2ne (Fin.ext h)
        have hval1 : i.val ≠ n - 1 := fun h => hnm1ne (Fin.ext h)
        exact ⟨by omega, by omega, hadj⟩
    have hpend_notI : p.1 ⟨n - 1, by omega⟩ ∉ I :=
      hamPath_endpoint_not_mem_I hn H cyc I hI_indep hcyc_adj hout_sub p.1 p.2.2.2
        (by rw [← h0_eq, p.2.1]; exact h0)
    have hodd_H : Odd N.card := hHdeg ▸ hodd _ hpend_notI
    have h0_ne_nm2 : (0 : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hcard1 : (N.erase ⟨n - 2, by omega⟩).card + 1 = N.card := card_erase_add_one hnm2
    rw [hLdeg, hS_eq]
    by_cases hclose : H.Adj (p.1 ⟨n - 1, by omega⟩) (p.1 0)
    · have h0_mem : (0 : Fin n) ∈ N.erase ⟨n - 2, by omega⟩ :=
        mem_erase.mpr ⟨h0_ne_nm2, mem_filter.mpr ⟨mem_univ _, hclose⟩⟩
      have hcard2 := card_erase_add_one h0_mem
      have hoddS : Odd ((N.erase ⟨n - 2, by omega⟩).erase 0).card := by
        obtain ⟨k, hk⟩ := hodd_H
        exact ⟨k - 1, by omega⟩
      simp [hclose, hoddS]
    · have h0_nmem : (0 : Fin n) ∉ N.erase ⟨n - 2, by omega⟩ := fun h =>
        hclose (mem_filter.mp (mem_erase.mp h).2).2
      rw [Finset.erase_eq_of_notMem h0_nmem]
      have hevenS : ¬ Odd (N.erase ⟨n - 2, by omega⟩).card := by
        obtain ⟨k, hk⟩ := hodd_H
        rw [Nat.odd_iff]; omega
      simp [hclose, hevenS]
  have heven_odd : Even (univ.filter (fun p : P => Odd (L.degree p))).card := by
    have hhand := L.sum_degrees_eq_twice_card_edges
    have hmod2 : (∑ p : P, L.degree p) % 2 = 0 := by rw [hhand]; omega
    have hsum_mod : (∑ p : P, L.degree p) % 2 =
        (univ.filter (fun p : P => Odd (L.degree p))).card % 2 := by
      have h1 : ∀ S : Finset P, (∑ p ∈ S, L.degree p) % 2 =
          (S.filter (fun p => Odd (L.degree p))).card % 2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hodd_a : Odd (L.degree a)
          · have ha_not : a ∉ s.filter (fun p => Odd (L.degree p)) := fun h =>
              ha (mem_filter.mp h).1
            rw [if_pos hodd_a, card_insert_of_notMem ha_not]
            rw [Nat.odd_iff] at hodd_a
            omega
          · rw [if_neg hodd_a]
            rw [Nat.odd_iff] at hodd_a
            omega
      exact h1 univ
    rw [Nat.even_iff]; omega
  have hcyc_path : IsPath cyc := by
    refine ⟨rfl, rfl, fun k => ?_⟩
    have hstep : (⟨k.val, by omega⟩ : Fin n) + 1 = ⟨k.val + 1, by omega⟩ := by
      ext; simp [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]
    rw [← hstep]
    exact hcyc_adj ⟨k.val, by omega⟩
  let p0 : P := ⟨cyc, hcyc_path⟩
  have hp0_odd : Odd (L.degree p0) := by
    rw [hdeg_parity]
    have hlast_step : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      ext; simp [Fin.val_add, h1val, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hlast_adj := hcyc_adj ⟨n - 1, by omega⟩
    rw [hlast_step] at hlast_adj
    exact hlast_adj
  have hp0_mem : p0 ∈ univ.filter (fun p : P => Odd (L.degree p)) :=
    mem_filter.mpr ⟨mem_univ _, hp0_odd⟩
  have hcard_ge : 2 ≤ (univ.filter (fun p : P => Odd (L.degree p))).card := by
    have hpos : 1 ≤ (univ.filter (fun p : P => Odd (L.degree p))).card :=
      Finset.one_le_card.mpr ⟨p0, hp0_mem⟩
    obtain ⟨k, hk⟩ := heven_odd
    omega
  have hne_er : ((univ.filter (fun p : P => Odd (L.degree p))).erase p0).Nonempty := by
    rw [← Finset.card_pos]
    have := card_erase_add_one hp0_mem
    omega
  obtain ⟨p1, hp1⟩ := hne_er
  have hp1_ne : p1.1 ≠ cyc := fun h => (mem_erase.mp hp1).1 (Subtype.ext h)
  have hp1_close : H.Adj (p1.1 ⟨n - 1, by omega⟩) (p1.1 0) :=
    (hdeg_parity p1).mp (mem_filter.mp (mem_erase.mp hp1).2).2
  refine ⟨p1.1, p1.2.1, p1.2.2.1, hp1_ne, fun i => ?_⟩
  by_cases hi : i.val + 1 < n
  · have hstep : i + 1 = ⟨i.val + 1, hi⟩ := by
      ext; simp [Fin.val_add, h1val, Nat.mod_eq_of_lt hi]
    rw [hstep]
    exact p1.2.2.2 ⟨i.val, by omega⟩
  · have hi_lt := i.isLt
    have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hstep : i + 1 = 0 := by
      rw [hi_eq]; ext; simp [Fin.val_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hstep, hi_eq]
    exact hp1_close

end Lollipop

end ThomasonLollipop


namespace ThomassenStrongInd

open Finset SimpleGraph ThomasonLollipop

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- Characterization of edges of a cycle `cyc : Fin n ≃ W`. -/
lemma mem_cycEdges_iff {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) (u v : W) :
    s(u, v) ∈ cycEdges cyc ↔ v = cyc (cyc.symm u + 1) ∨ v = cyc (cyc.symm u - 1) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    rw [cycEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hi_eq : i = cyc.symm u := by rw [← h1, Equiv.symm_apply_apply]
      rw [← h2, hi_eq]
    · right
      have hi_eq : i + 1 = cyc.symm u := by rw [← h2, Equiv.symm_apply_apply]
      have : i = cyc.symm u - 1 := by rw [← hi_eq, add_sub_cancel_right]
      rw [← h1, this]
  · rintro (rfl | rfl)
    · refine mem_image.mpr ⟨cyc.symm u, mem_univ _, ?_⟩
      simp [cycEdge]
    · refine mem_image.mpr ⟨cyc.symm u - 1, mem_univ _, ?_⟩
      simp [cycEdge, Sym2.eq_swap]

/-- Auxiliary graph `H0 = C ∪ {(v, r v) | v ∉ I}`. -/
def auxGraph {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) (I : Finset W) (r : W → W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (s(u, v) ∈ cycEdges cyc ∨ (u ∉ I ∧ r u = v) ∨ (v ∉ I ∧ r v = u))
  symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, by
    rw [Sym2.eq_swap] at h
    tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma fin_ofNat_val_lt {n : ℕ} [NeZero n] (d : ℕ) (hd : d < n) :
    (Fin.ofNat n d).val = d := by
  simp [Fin.val_ofNat, Nat.mod_eq_of_lt hd]

lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext; simp [Fin.val_add, Fin.val_ofNat, Nat.add_mod]

lemma fin_ofNat_zero {n : ℕ} [NeZero n] : Fin.ofNat n 0 = 0 := rfl
lemma fin_ofNat_one {n : ℕ} [NeZero n] : Fin.ofNat n 1 = 1 := rfl

lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this
  have h1val : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
  have hv := congrArg Fin.val h1
  rw [h1val, Fin.val_zero] at hv
  omega

lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i + 1 := by
  intro h
  have hstep : (i + 1) + 1 = i := by
    have := congrArg (fun x => x + 1) h
    rw [sub_add_cancel] at this
    exact this.symm
  have h1val : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
  have hmod := congrArg Fin.val hstep
  simp only [Fin.val_add, h1val, Nat.mod_add_mod] at hmod
  have hilt := i.isLt
  by_cases hlt : i.val + 1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

omit [Fintype W] in
lemma auxGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ W) (I : Finset W)
    (r : W → W) (hr_mem : ∀ v : W, v ∉ I → r v ∈ I) (u v : W) :
    (auxGraph cyc I r).Adj u v ↔ s(u, v) ∈ cycEdges cyc ∨ (u ∉ I ∧ r u = v) ∨ (v ∉ I ∧ r v = u) := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro heq; subst heq
    rcases h with hc | ⟨hu, hru⟩ | ⟨hu, hru⟩
    · rw [mem_cycEdges_iff] at hc
      rcases hc with h1 | h1
      · have h1' : cyc (cyc.symm u) = cyc (cyc.symm u + 1) := by simpa using h1
        exact fin_add_one_ne_self hn (cyc.symm u) (cyc.injective h1').symm
      · have h1' : cyc (cyc.symm u) = cyc (cyc.symm u - 1) := by simpa using h1
        have h2 : cyc.symm u = cyc.symm u - 1 := cyc.injective h1'
        have : (cyc.symm u - 1) + 1 = cyc.symm u - 1 := by rw [sub_add_cancel, ← h2]
        exact fin_add_one_ne_self hn (cyc.symm u - 1) this
    · exact hu (hru ▸ hr_mem u hu)
    · exact hu (hru ▸ hr_mem u hu)

omit [Fintype W] in
lemma auxGraph_cyc_adj {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ W) (I : Finset W)
    (r : W → W) (hr_mem : ∀ v : W, v ∉ I → r v ∈ I) (i : Fin n) :
    (auxGraph cyc I r).Adj (cyc i) (cyc (i + 1)) := by
  rw [auxGraph_adj_iff hn cyc I r hr_mem]
  left
  exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

omit [Fintype W] in
lemma auxGraph_I_indep {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) (I : Finset W) (r : W → W)
    (hI_indep : ∀ i : Fin n, ¬ (cyc i ∈ I ∧ cyc (i + 1) ∈ I)) :
    ∀ u ∈ I, ∀ v ∈ I, ¬ (auxGraph cyc I r).Adj u v := by
  intro u hu v hv hadj
  rcases hadj.2 with hc | ⟨hu', _⟩ | ⟨hv', _⟩
  · obtain ⟨i, _, hi⟩ := mem_image.mp hc
    rw [cycEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hI_indep i ⟨h1 ▸ hu, h2 ▸ hv⟩
    · exact hI_indep i ⟨h1 ▸ hv, h2 ▸ hu⟩
  · exact hu' hu
  · exact hv' hv

omit [Fintype W] in
lemma auxGraph_out_sub {n : ℕ} [NeZero n] (cyc : Fin n ≃ W) (I : Finset W) (r : W → W)
    (hr_mem : ∀ v : W, v ∉ I → r v ∈ I) :
    ∀ u v : W, u ∉ I → v ∉ I → (auxGraph cyc I r).Adj u v → s(u, v) ∈ cycEdges cyc := by
  intro u v hu hv hadj
  rcases hadj.2 with hc | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hc
  · exact absurd (hr_mem u hu) hv
  · exact absurd (hr_mem v hv) hu

lemma auxGraph_deg_outside {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ W) (I : Finset W)
    (r : W → W) (hr_mem : ∀ v : W, v ∉ I → r v ∈ I)
    (hr_noncyc : ∀ v : W, v ∉ I → s(v, r v) ∉ cycEdges cyc)
    [DecidableRel (auxGraph cyc I r).Adj] (v : W) (hv : v ∉ I) :
    (auxGraph cyc I r).degree v = 3 := by
  let a := cyc (cyc.symm v - 1)
  let b := cyc (cyc.symm v + 1)
  let c := r v
  have hneigh : (auxGraph cyc I r).neighborFinset v = {a, b, c} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, auxGraph_adj_iff hn cyc I r hr_mem,
      mem_insert, mem_insert, mem_singleton, mem_cycEdges_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨_, rfl⟩ | ⟨hw, hreq⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exfalso; exact hv (hreq ▸ hr_mem w hw)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl ⟨hv, rfl⟩)
  have hab : a ≠ b := fun h => fin_sub_one_ne_add_one hn (cyc.symm v) (cyc.injective h)
  have hac : a ≠ c := fun h => hr_noncyc v hv (by
    change s(v, c) ∈ cycEdges cyc; rw [← h, mem_cycEdges_iff]; exact Or.inr rfl)
  have hbc : b ≠ c := fun h => hr_noncyc v hv (by
    change s(v, c) ∈ cycEdges cyc; rw [← h, mem_cycEdges_iff]; exact Or.inl rfl)
  rw [SimpleGraph.degree, hneigh]
  simp [hab, hac, hbc]

/-- Number of green (non-`cyc`) edges incident to `x` in a cycle `cyc'`. -/
def greenDeg {n : ℕ} [NeZero n] (cyc cyc' : Fin n ≃ W) (x : W) : ℕ :=
  (if s(x, cyc' (cyc'.symm x - 1)) ∉ cycEdges cyc then 1 else 0) +
  (if s(x, cyc' (cyc'.symm x + 1)) ∉ cycEdges cyc then 1 else 0)

omit [Fintype W] in
lemma greenDeg_le_two {n : ℕ} [NeZero n] (cyc cyc' : Fin n ≃ W) (x : W) :
    greenDeg cyc cyc' x ≤ 2 := by
  unfold greenDeg; split_ifs <;> omega

omit [Fintype W] in
lemma greenDeg_eq_zero_red_edges {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc cyc' : Fin n ≃ W)
    (x : W) (hg : greenDeg cyc cyc' x = 0) :
    s(x, cyc (cyc.symm x + 1)) ∈ cycEdges cyc' ∧ s(x, cyc (cyc.symm x - 1)) ∈ cycEdges cyc' := by
  unfold greenDeg at hg
  have h1 : s(x, cyc' (cyc'.symm x - 1)) ∈ cycEdges cyc := by
    by_contra h; rw [if_pos h] at hg; split_ifs at hg <;> omega
  have h2 : s(x, cyc' (cyc'.symm x + 1)) ∈ cycEdges cyc := by
    by_contra h; rw [if_pos h] at hg; split_ifs at hg <;> omega
  rw [mem_cycEdges_iff] at h1 h2
  have hne : cyc' (cyc'.symm x - 1) ≠ cyc' (cyc'.symm x + 1) :=
    fun h => fin_sub_one_ne_add_one hn (cyc'.symm x) (cyc'.injective h)
  have hm1 : s(x, cyc' (cyc'.symm x - 1)) ∈ cycEdges cyc' := by
    rw [mem_cycEdges_iff]; exact Or.inr rfl
  have hm2 : s(x, cyc' (cyc'.symm x + 1)) ∈ cycEdges cyc' := by
    rw [mem_cycEdges_iff]; exact Or.inl rfl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨h1 ▸ hm1, h2 ▸ hm2⟩
  · exact ⟨h2 ▸ hm2, h1 ▸ hm1⟩
  · exact absurd (h1.trans h2.symm) hne

omit [Fintype W] in
lemma greenDeg_eq_two_no_red_edge {n : ℕ} [NeZero n] (cyc cyc' : Fin n ≃ W)
    (x w : W) (hg : greenDeg cyc cyc' x = 2) (hred : s(x, w) ∈ cycEdges cyc) :
    s(x, w) ∉ cycEdges cyc' := by
  unfold greenDeg at hg
  have h1 : s(x, cyc' (cyc'.symm x - 1)) ∉ cycEdges cyc := by
    by_contra h; rw [if_neg (not_not.mpr h)] at hg; split_ifs at hg <;> omega
  have h2 : s(x, cyc' (cyc'.symm x + 1)) ∉ cycEdges cyc := by
    by_contra h; rw [if_neg (not_not.mpr h)] at hg; split_ifs at hg <;> omega
  intro hmem
  rw [mem_cycEdges_iff] at hmem
  rcases hmem with rfl | rfl
  · exact h2 hred
  · exact h1 hred

/-- Helper for the inductive step: lift a 3-periodic reduced Hamiltonian cycle `cycR` on
`Fin (3 * k)` back to a Hamiltonian cycle `cyc2` on `W` with strictly fewer green-degree-2 vertices. -/
private lemma block_lift_reduce {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (cyc : Fin n ≃ W) (I : Finset W) (r : W → W) (hr_mem : ∀ v : W, v ∉ I → r v ∈ I)
    (Z : Finset W) (k : ℕ) [NeZero k] [NeZero (3 * k)] (hk2 : 2 ≤ k)
    (zPos : Fin k ↪o Fin n) (hzPos_mem : ∀ t : Fin k, cyc (zPos t) ∈ Z)
    (gap : Fin k → ℕ) (hgap_ge3 : ∀ t : Fin k, 3 ≤ gap t)
    (hsum_gap : ∑ t : Fin k, gap t = n)
    (hzPos_add_gap : ∀ t : Fin k, zPos t + Fin.ofNat n (gap t) = zPos (t + 1))
    (hposOf_inj : Function.Injective (fun p : Σ t : Fin k, Fin (gap t) => zPos p.1 + Fin.ofNat n p.2.val))
    (wRed : Fin (3 * k) → W)
    (hwRed_0 : ∀ t : Fin k, wRed ⟨3 * t.val, by omega⟩ = cyc (zPos t))
    (hwRed_1 : ∀ t : Fin k, wRed ⟨3 * t.val + 1, by omega⟩ = cyc (zPos t + 1))
    (hwRed_2 : ∀ t : Fin k, wRed ⟨3 * t.val + 2, by omega⟩ = cyc (zPos (t + 1) - 1))
    (hwRed_nonI : ∀ u : Fin (3 * k), u.val % 3 ≠ 0 → wRed u ∉ I)
    (K_red : SimpleGraph (Fin (3 * k)))
    (hK_to_H0 : ∀ u v : Fin (3 * k), K_red.Adj u v → (u.val % 3 = 0 ∨ v.val % 3 = 0) →
      (auxGraph cyc I r).Adj (wRed u) (wRed v))
    (hK_green : ∀ a b : Fin (3 * k), K_red.Adj a b →
      s(a, b) ∉ cycEdges (Equiv.refl (Fin (3 * k))) → s(wRed a, wRed b) ∉ cycEdges cyc)
    (cycR : Fin (3 * k) ≃ Fin (3 * k))
    (hR0 : cycR 0 = 0) (hR1 : cycR 1 = 1)
    (hRadj : ∀ i : Fin (3 * k), K_red.Adj (cycR i) (cycR (i + 1)))
    (hR_new : ∃ u : Fin (3 * k), cycEdge cycR u ∉ cycEdges (Equiv.refl (Fin (3 * k))))
    (hR_per : ∀ q (hq : q < k),
      (cycR ⟨3 * q, by omega⟩).val % 3 = 0 ∧
      ∃ t : Fin k,
        (cycR ⟨3 * q + 1, by omega⟩ = ⟨3 * t.val + 1, by omega⟩ ∧
         cycR ⟨3 * q + 2, by omega⟩ = ⟨3 * t.val + 2, by omega⟩) ∨
        (cycR ⟨3 * q + 1, by omega⟩ = ⟨3 * t.val + 2, by omega⟩ ∧
         cycR ⟨3 * q + 2, by omega⟩ = ⟨3 * t.val + 1, by omega⟩)) :
    ∃ cyc2 : Fin n ≃ W,
      (∀ i : Fin n, (auxGraph cyc I r).Adj (cyc2 i) (cyc2 (i + 1))) ∧
      (∃ i : Fin n, cycEdge cyc2 i ∉ cycEdges cyc) ∧
      I.filter (fun x => greenDeg cyc cyc2 x = 2) ⊆ Z.erase (cyc (zPos ⟨0, by omega⟩)) := by
  classical
  let H0 := auxGraph cyc I r
  have hH0_cyc : ∀ i : Fin n, H0.Adj (cyc i) (cyc (i + 1)) := auxGraph_cyc_adj hn cyc I r hr_mem
  have h1k : (1 : Fin k).val = 1 := fin_val_one_of_gt (by omega)
  have h1_3k : (1 : Fin (3 * k)).val = 1 := fin_val_one_of_gt (by omega)
  have h1n : (1 : Fin n).val = 1 := fin_val_one_of_gt (by omega)
  let posOf : (Σ t : Fin k, Fin (gap t)) → Fin n := fun p => zPos p.1 + Fin.ofNat n p.2.val
  -- Extract the two permutations sIdx, tIdx : Fin k → Fin k and direction fwd : Fin k → Bool!
  let sIdx : Fin k → Fin k := fun q => ⟨(cycR ⟨3 * q.val, by omega⟩).val / 3, by omega⟩
  let tIdx : Fin k → Fin k := fun q => ⟨(cycR ⟨3 * q.val + 1, by omega⟩).val / 3, by omega⟩
  let fwd : Fin k → Bool := fun q => decide ((cycR ⟨3 * q.val + 1, by omega⟩).val % 3 = 1)
  have hsIdx_eq : ∀ q : Fin k, cycR ⟨3 * q.val, by omega⟩ = ⟨3 * (sIdx q).val, by omega⟩ := by
    intro q
    have hm0 := (hR_per q.val q.isLt).1
    exact Fin.ext (by dsimp [sIdx]; omega)
  have htIdx_eq : ∀ q : Fin k,
      (fwd q = true → cycR ⟨3 * q.val + 1, by omega⟩ = ⟨3 * (tIdx q).val + 1, by omega⟩ ∧
        cycR ⟨3 * q.val + 2, by omega⟩ = ⟨3 * (tIdx q).val + 2, by omega⟩) ∧
      (fwd q = false → cycR ⟨3 * q.val + 1, by omega⟩ = ⟨3 * (tIdx q).val + 2, by omega⟩ ∧
        cycR ⟨3 * q.val + 2, by omega⟩ = ⟨3 * (tIdx q).val + 1, by omega⟩) := by
    intro q
    obtain ⟨_, t, hper⟩ := hR_per q.val q.isLt
    rcases hper with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht_eq : (tIdx q).val = t.val := by dsimp [tIdx]; rw [h1]; dsimp; omega
      have hfw : fwd q = true := by simp [fwd, h1]
      have h1' : cycR ⟨3 * q.val + 1, by omega⟩ = ⟨3 * (tIdx q).val + 1, by omega⟩ :=
        h1.trans (Fin.ext (by dsimp; omega))
      have h2' : cycR ⟨3 * q.val + 2, by omega⟩ = ⟨3 * (tIdx q).val + 2, by omega⟩ :=
        h2.trans (Fin.ext (by dsimp; omega))
      exact ⟨fun _ => ⟨h1', h2'⟩, fun h => by rw [hfw] at h; contradiction⟩
    · have ht_eq : (tIdx q).val = t.val := by dsimp [tIdx]; rw [h1]; dsimp; omega
      have hfw : fwd q = false := by simp [fwd, h1]
      have h1' : cycR ⟨3 * q.val + 1, by omega⟩ = ⟨3 * (tIdx q).val + 2, by omega⟩ :=
        h1.trans (Fin.ext (by dsimp; omega))
      have h2' : cycR ⟨3 * q.val + 2, by omega⟩ = ⟨3 * (tIdx q).val + 1, by omega⟩ :=
        h2.trans (Fin.ext (by dsimp; omega))
      exact ⟨fun h => by rw [hfw] at h; contradiction, fun _ => ⟨h1', h2'⟩⟩
  have hsIdx_inj : Function.Injective sIdx := by
    intro q1 q2 heq
    have h1 : cycR ⟨3 * q1.val, by omega⟩ = cycR ⟨3 * q2.val, by omega⟩ := by
      rw [hsIdx_eq q1, hsIdx_eq q2]; exact Fin.ext (by dsimp; rw [heq])
    have := congrArg Fin.val (cycR.injective h1); dsimp at this
    exact Fin.ext (by omega)
  have htIdx_inj : Function.Injective tIdx := by
    intro q1 q2 heq
    by_contra hne
    have h12 : ∀ a b : Fin k, a ≠ b → tIdx a = tIdx b → False := by
      intro a b hab hteq
      have ha := htIdx_eq a
      have hb := htIdx_eq b
      cases hfa : fwd a <;> cases hfb : fwd b
      · have h1 := (ha.2 hfa).1; have h2 := (hb.2 hfb).1
        have h12' : cycR ⟨3 * a.val + 1, by omega⟩ = cycR ⟨3 * b.val + 1, by omega⟩ :=
          h1.trans ((Fin.ext (by dsimp; rw [hteq])).trans h2.symm)
        have := congrArg Fin.val (cycR.injective h12'); dsimp at this
        exact hab (Fin.ext (by omega))
      · have h1 := (ha.2 hfa).1; have h2 := (hb.1 hfb).2
        have h12' : cycR ⟨3 * a.val + 1, by omega⟩ = cycR ⟨3 * b.val + 2, by omega⟩ :=
          h1.trans ((Fin.ext (by dsimp; rw [hteq])).trans h2.symm)
        have := congrArg Fin.val (cycR.injective h12'); dsimp at this; omega
      · have h1 := (ha.1 hfa).1; have h2 := (hb.2 hfb).2
        have h12' : cycR ⟨3 * a.val + 1, by omega⟩ = cycR ⟨3 * b.val + 2, by omega⟩ :=
          h1.trans ((Fin.ext (by dsimp; rw [hteq])).trans h2.symm)
        have := congrArg Fin.val (cycR.injective h12'); dsimp at this; omega
      · have h1 := (ha.1 hfa).1; have h2 := (hb.1 hfb).1
        have h12' : cycR ⟨3 * a.val + 1, by omega⟩ = cycR ⟨3 * b.val + 1, by omega⟩ :=
          h1.trans ((Fin.ext (by dsimp; rw [hteq])).trans h2.symm)
        have := congrArg Fin.val (cycR.injective h12'); dsimp at this
        exact hab (Fin.ext (by omega))
    exact h12 q1 q2 hne heq
  have htIdx_bij : Function.Bijective tIdx := (Finite.injective_iff_bijective).mp htIdx_inj
  -- Unsuppress cycR via prefix-sum bijection Φ : (Σ q, Fin (gap (tIdx q))) ≃ Fin n
  let len : Fin k → ℕ := fun q => gap (tIdx q)
  have hlen_ge3 : ∀ q : Fin k, 3 ≤ len q := fun q => hgap_ge3 (tIdx q)
  have hsum_len : ∑ q : Fin k, len q = n := by
    have := Equiv.sum_comp (Equiv.ofBijective tIdx htIdx_bij) gap
    simpa [len] using this.trans hsum_gap
  let pref : ℕ → ℕ := fun m => ∑ i ∈ univ.filter (fun i : Fin k => i.val < m), len i
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_k : pref k = n := by
    have hfilt : univ.filter (fun i : Fin k => i.val < k) = univ := by ext i; simp
    simp only [pref, hfilt]; exact hsum_len
  have hpref_step : ∀ q : Fin k, pref (q.val + 1) = pref q.val + len q := by
    intro q
    have hsplit : univ.filter (fun i : Fin k => i.val < q.val + 1) =
        insert q (univ.filter (fun i : Fin k => i.val < q.val)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : q ∉ univ.filter (fun i : Fin k => i.val < q.val) := by simp
    dsimp only [pref]
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hpref_mono : ∀ a b : ℕ, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hpref_lt : ∀ (q : Fin k) (d : Fin (len q)), pref q.val + d.val < n := by
    intro q d
    have h1 : pref (q.val + 1) ≤ pref k := hpref_mono (q.val + 1) k q.isLt
    rw [hpref_step q, hpref_k] at h1
    have := d.isLt; omega
  let Φ_fn : (Σ q : Fin k, Fin (len q)) → Fin n :=
    fun p => ⟨pref p.1.val + p.2.val, hpref_lt p.1 p.2⟩
  have hΦ_inj : Function.Injective Φ_fn := by
    rintro ⟨q1, d1⟩ ⟨q2, d2⟩ heq
    have hv : pref q1.val + d1.val = pref q2.val + d2.val := congrArg Fin.val heq
    have hq : q1 = q2 := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have h1 := hpref_mono (q1.val + 1) q2.val hlt
        rw [hpref_step q1] at h1; have := d1.isLt; omega
      · have h1 := hpref_mono (q2.val + 1) q1.val hgt
        rw [hpref_step q2] at h1; have := d2.isLt; omega
    subst hq
    have hd : d1 = d2 := Fin.ext (by omega)
    rw [hd]
  have hΦ_bij : Function.Bijective Φ_fn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsum_len
  let Φ : (Σ q : Fin k, Fin (len q)) ≃ Fin n := Equiv.ofBijective Φ_fn hΦ_bij
  -- Define Ψ_fn : (Σ q, Fin (len q)) → W
  let Ψ_fn : (Σ q : Fin k, Fin (len q)) → W := fun p =>
    if h0 : p.2.val = 0 then cyc (posOf ⟨sIdx p.1, ⟨0, by have := hgap_ge3 (sIdx p.1); omega⟩⟩)
    else if fwd p.1 then cyc (posOf ⟨tIdx p.1, p.2⟩)
    else cyc (posOf ⟨tIdx p.1, ⟨len p.1 - p.2.val, by
      have hp2 : p.2.val < gap (tIdx p.1) := p.2.isLt
      change gap (tIdx p.1) - p.2.val < gap (tIdx p.1); omega⟩⟩)
  have hΨ_inj : Function.Injective Ψ_fn := by
    rintro ⟨q1, d1⟩ ⟨q2, d2⟩ heq
    dsimp only [Ψ_fn] at heq
    by_cases h1 : d1.val = 0 <;> by_cases h2 : d2.val = 0
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hp := hposOf_inj (cyc.injective heq)
      have hs : sIdx q1 = sIdx q2 := congrArg Sigma.fst hp
      have hq : q1 = q2 := hsIdx_inj hs
      subst hq
      have hd : d1 = d2 := Fin.ext (by omega)
      rw [hd]
    · exfalso
      simp only [h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · have hp := hposOf_inj (cyc.injective heq)
        have hval := congrArg (fun p : Σ t : Fin k, Fin (gap t) => p.2.val) hp
        dsimp at hval; omega
      · have hp := hposOf_inj (cyc.injective heq)
        have hval := congrArg (fun p : Σ t : Fin k, Fin (gap t) => p.2.val) hp
        dsimp at hval; have := d2.isLt; omega
    · exfalso
      simp only [h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · have hp := hposOf_inj (cyc.injective heq)
        have hval := congrArg (fun p : Σ t : Fin k, Fin (gap t) => p.2.val) hp
        dsimp at hval; omega
      · have hp := hposOf_inj (cyc.injective heq)
        have hval := congrArg (fun p : Σ t : Fin k, Fin (gap t) => p.2.val) hp
        dsimp at hval; have := d1.isLt; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      split_ifs at heq with hf1 hf2 hf2
      · have hp := hposOf_inj (cyc.injective heq)
        have hq : q1 = q2 := htIdx_inj (congrArg Sigma.fst hp)
        subst hq
        have hd : d1 = d2 := by cases hp; rfl
        rw [hd]
      · have hp := hposOf_inj (cyc.injective heq)
        have hq : q1 = q2 := htIdx_inj (congrArg Sigma.fst hp)
        subst hq; rw [hf1] at hf2; exact absurd rfl hf2
      · have hp := hposOf_inj (cyc.injective heq)
        have hq : q1 = q2 := htIdx_inj (congrArg Sigma.fst hp)
        subst hq; rw [hf2] at hf1; exact absurd rfl hf1
      · have hp := hposOf_inj (cyc.injective heq)
        have hq : q1 = q2 := htIdx_inj (congrArg Sigma.fst hp)
        subst hq
        have hveq : len q1 - d1.val = len q1 - d2.val :=
          congrArg (fun p : Σ t : Fin k, Fin (gap t) => p.2.val) hp
        have := d1.isLt; have := d2.isLt
        have hd : d1 = d2 := Fin.ext (by omega)
        rw [hd]
  have hΨ_bij : Function.Bijective Ψ_fn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΨ_inj, ?_⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [hsum_len, ← Fintype.card_fin n]
    exact Fintype.card_congr cyc
  let Ψ : (Σ q : Fin k, Fin (len q)) ≃ W := Equiv.ofBijective Ψ_fn hΨ_bij
  let cyc2 : Fin n ≃ W := Φ.symm.trans Ψ
  have hcyc2_apply : ∀ (q : Fin k) (d : Fin (len q)), cyc2 (Φ ⟨q, d⟩) = Ψ_fn ⟨q, d⟩ := by
    intro q d; simp [cyc2, Ψ]
  -- Endpoints of block q equal wRed (cycR (3*q)), wRed (cycR (3*q+1)), wRed (cycR (3*q+2))
  have hΨ_0 : ∀ q : Fin k,
      Ψ_fn ⟨q, ⟨0, by have := hlen_ge3 q; omega⟩⟩ = wRed (cycR ⟨3 * q.val, by omega⟩) := by
    intro q
    rw [hsIdx_eq q, hwRed_0]
    dsimp only [Ψ_fn]
    simp only [↓reduceDIte, posOf, fin_ofNat_zero, add_zero]
  have hΨ_1 : ∀ q : Fin k,
      Ψ_fn ⟨q, ⟨1, by have := hlen_ge3 q; omega⟩⟩ = wRed (cycR ⟨3 * q.val + 1, by omega⟩) := by
    intro q
    cases hfw : fwd q
    · rw [(htIdx_eq q).2 hfw |>.1, hwRed_2]
      dsimp only [Ψ_fn]
      simp only [one_ne_zero, ↓reduceDIte, hfw, Bool.false_eq_true, ↓reduceIte, posOf]
      have hge3 := hgap_ge3 (tIdx q)
      have heq : zPos (tIdx q) + Fin.ofNat n (gap (tIdx q) - 1) = zPos (tIdx q + 1) - 1 := by
        rw [← hzPos_add_gap (tIdx q)]
        have : Fin.ofNat n (gap (tIdx q)) = Fin.ofNat n (gap (tIdx q) - 1) + 1 := by
          rw [← fin_ofNat_one, ← fin_ofNat_add, Nat.sub_add_cancel (by omega)]
        rw [this, ← add_assoc, add_sub_cancel_right]
      exact congrArg cyc heq
    · rw [(htIdx_eq q).1 hfw |>.1, hwRed_1]
      dsimp only [Ψ_fn]
      simp only [one_ne_zero, ↓reduceDIte, hfw, ↓reduceIte, posOf, fin_ofNat_one]
  have hΨ_last : ∀ q : Fin k,
      Ψ_fn ⟨q, ⟨len q - 1, by have := hlen_ge3 q; omega⟩⟩ =
        wRed (cycR ⟨3 * q.val + 2, by omega⟩) := by
    intro q
    have hge3 := hgap_ge3 (tIdx q)
    have hq3 := hlen_ge3 q
    cases hfw : fwd q
    · rw [(htIdx_eq q).2 hfw |>.2, hwRed_1]
      dsimp only [Ψ_fn]
      simp only [show len q - 1 ≠ 0 by omega, ↓reduceDIte, hfw, Bool.false_eq_true, ↓reduceIte, posOf]
      have hsub : len q - (len q - 1) = 1 := by omega
      rw [hsub, fin_ofNat_one]
    · rw [(htIdx_eq q).1 hfw |>.2, hwRed_2]
      dsimp only [Ψ_fn]
      simp only [show len q - 1 ≠ 0 by omega, ↓reduceDIte, hfw, ↓reduceIte, posOf]
      have heq : zPos (tIdx q) + Fin.ofNat n (gap (tIdx q) - 1) = zPos (tIdx q + 1) - 1 := by
        rw [← hzPos_add_gap (tIdx q)]
        have : Fin.ofNat n (gap (tIdx q)) = Fin.ofNat n (gap (tIdx q) - 1) + 1 := by
          rw [← fin_ofNat_one, ← fin_ofNat_add, Nat.sub_add_cancel (by omega)]
        rw [this, ← add_assoc, add_sub_cancel_right]
      exact congrArg cyc heq
  -- Φ (q, d) + 1 formula
  have hΦ_succ : ∀ (q : Fin k) (d : Fin (len q)),
      (∀ h : d.val + 1 < len q, Φ ⟨q, d⟩ + 1 = Φ ⟨q, ⟨d.val + 1, h⟩⟩) ∧
      (d.val + 1 = len q → Φ ⟨q, d⟩ + 1 = Φ ⟨q + 1, ⟨0, by have := hlen_ge3 (q + 1); omega⟩⟩) := by
    intro q d
    constructor
    · intro hlt
      have hlt_n := hpref_lt q ⟨d.val + 1, hlt⟩
      ext; simp [Φ, Φ_fn, Fin.val_add, Nat.mod_eq_of_lt (by omega : pref q.val + d.val + 1 < n)]
      omega
    · intro heq
      by_cases hql : q.val + 1 < k
      · have hq1 : (q + 1).val = q.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hql]
        have hlt_n : pref (q.val + 1) < n := by
          have := hpref_lt (q + 1) ⟨0, by have := hlen_ge3 (q + 1); omega⟩
          rw [hq1] at this; omega
        ext; simp only [Φ, Φ_fn, Equiv.ofBijective_apply, Fin.val_add, h1n, hq1, add_zero]
        have hsum : pref q.val + d.val + 1 = pref (q.val + 1) := by rw [hpref_step q]; omega
        rw [hsum, Nat.mod_eq_of_lt hlt_n]
      · have hq_last : q.val = k - 1 := by have := q.isLt; omega
        have hq1 : (q + 1).val = 0 := by
          simp [Fin.val_add, hq_last, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hsum : pref q.val + d.val + 1 = n := by
          have h1 := hpref_step q
          have : q.val + 1 = k := by omega
          rw [this, hpref_k] at h1; omega
        ext; simp [Φ, Φ_fn, Fin.val_add, hq1, hpref_zero, hsum]
  -- Verify cyc2 is a Hamiltonian cycle of H0!
  have hcyc2_adj : ∀ i : Fin n, H0.Adj (cyc2 i) (cyc2 (i + 1)) := by
    intro i
    obtain ⟨⟨q, d⟩, rfl⟩ := Φ.surjective i
    have hq3 := hlen_ge3 q
    by_cases hd0 : d.val = 0
    · have hd_eq : d = ⟨0, by omega⟩ := Fin.ext hd0
      rw [hd_eq, (hΦ_succ q ⟨0, by omega⟩).1 (by omega),
        hcyc2_apply, hcyc2_apply, hΨ_0, hΨ_1]
      have hstep : (⟨3 * q.val, by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * q.val + 1, by omega⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 * q.val + 1 < 3 * k)]
      apply hK_to_H0
      · rw [← hstep]; exact hRadj ⟨3 * q.val, by omega⟩
      · left; exact (hR_per q.val q.isLt).1
    · by_cases hdl : d.val + 1 < len q
      · rw [(hΦ_succ q d).1 hdl, hcyc2_apply, hcyc2_apply]
        simp only [Ψ_fn, hd0, show d.val + 1 ≠ 0 by omega, ↓reduceDIte]
        cases hfw : fwd q
        · simp only [Bool.false_eq_true, ↓reduceIte, posOf]
          have hsub : Fin.ofNat n (len q - d.val) = Fin.ofNat n (len q - (d.val + 1)) + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]; congr 1; omega
          rw [hsub, ← add_assoc]
          exact (hH0_cyc _).symm
        · simp only [↓reduceIte, posOf]
          have hadd : Fin.ofNat n (d.val + 1) = Fin.ofNat n d.val + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]
          rw [hadd, ← add_assoc]
          exact hH0_cyc _
      · have hdeq : d.val + 1 = len q := by have := d.isLt; omega
        have hd_eq : d = ⟨len q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hd_eq, (hΦ_succ q ⟨len q - 1, by omega⟩).2 (by dsimp; omega),
          hcyc2_apply, hcyc2_apply, hΨ_last, hΨ_0]
        have hstep : (⟨3 * q.val + 2, by omega⟩ : Fin (3 * k)) + 1 =
            ⟨3 * (q + 1).val, by have := (q + 1).isLt; omega⟩ := by
          by_cases hql : q.val + 1 < k
          · have hq1 : (q + 1).val = q.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hql]
            ext; simp [Fin.val_add, hq1, Nat.mod_eq_of_lt (by omega : 3 * q.val + 2 + 1 < 3 * k)]
            omega
          · have hq_last : q.val = k - 1 := by have := q.isLt; omega
            have hq1 : (q + 1).val = 0 := by
              simp [Fin.val_add, hq_last, Nat.sub_add_cancel (by omega : 1 ≤ k)]
            ext; simp [Fin.val_add, hq1, hq_last]
            have : 3 * (k - 1) + 2 + 1 = 3 * k := by omega
            rw [this, Nat.mod_self]
        apply hK_to_H0
        · rw [← hstep]; exact hRadj ⟨3 * q.val + 2, by omega⟩
        · right; exact (hR_per (q + 1).val (q + 1).isLt).1
  -- Verify cyc2 has a green edge (from hR_new)
  have hcyc2_new : ∃ i : Fin n, cycEdge cyc2 i ∉ cycEdges cyc := by
    obtain ⟨u, hu_new⟩ := hR_new
    obtain ⟨q, hq_val⟩ : ∃ q : Fin k, q.val = u.val / 3 := ⟨⟨u.val / 3, by omega⟩, rfl⟩
    have hq_lt := q.isLt
    have hq3 := hlen_ge3 q
    have hrem : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · have hu_eq : u = ⟨3 * q.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hstep : u + 1 = ⟨3 * q.val + 1, by omega⟩ := by
        ext; simp only [Fin.val_add, h1_3k]
        have huval : u.val = 3 * q.val := by omega
        rw [huval, Nat.mod_eq_of_lt (by omega : 3 * q.val + 1 < 3 * k)]
      refine ⟨Φ ⟨q, ⟨0, by omega⟩⟩, ?_⟩
      rw [cycEdge, (hΦ_succ q _).1 (by dsimp; omega),
        hcyc2_apply, hcyc2_apply, hΨ_0, hΨ_1, ← hu_eq, ← hstep]
      exact hK_green _ _ (hRadj u) hu_new
    · exfalso
      have hu_eq : u = ⟨3 * q.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hstep : u + 1 = ⟨3 * q.val + 2, by omega⟩ := by
        ext; simp only [Fin.val_add, h1_3k]
        have huval : u.val = 3 * q.val + 1 := by omega
        rw [huval, Nat.mod_eq_of_lt (by omega : 3 * q.val + 1 + 1 < 3 * k)]
      have hc1 : cycR u = cycR ⟨3 * q.val + 1, by omega⟩ := congrArg cycR hu_eq
      have hc2 : cycR (u + 1) = cycR ⟨3 * q.val + 2, by omega⟩ := congrArg cycR hstep
      apply hu_new
      rw [cycEdge, hc1, hc2]
      obtain ⟨_, t, hper⟩ := hR_per q.val q.isLt
      have hst : (⟨3 * t.val + 1, by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * t.val + 2, by omega⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 * t.val + 1 + 1 < 3 * k)]
      rcases hper with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ← hst]; exact mem_image.mpr ⟨⟨3 * t.val + 1, by omega⟩, mem_univ _, rfl⟩
      · rw [h1, h2, Sym2.eq_swap, ← hst]
        exact mem_image.mpr ⟨⟨3 * t.val + 1, by omega⟩, mem_univ _, rfl⟩
    · have hu_eq : u = ⟨3 * q.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hstep : u + 1 = ⟨3 * (q + 1).val, by have := (q + 1).isLt; omega⟩ := by
        have huval : u.val = 3 * q.val + 2 := by omega
        by_cases hql : q.val + 1 < k
        · have hq1 : (q + 1).val = q.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hql]
          ext; simp only [Fin.val_add, h1_3k, hq1]
          rw [huval, Nat.mod_eq_of_lt (by omega : 3 * q.val + 2 + 1 < 3 * k)]; omega
        · have hq_last : q.val = k - 1 := by omega
          have hq1 : (q + 1).val = 0 := by
            simp [Fin.val_add, hq_last, Nat.sub_add_cancel (by omega : 1 ≤ k)]
          ext; simp only [Fin.val_add, h1_3k, hq1, mul_zero]
          have : u.val + 1 = 3 * k := by omega
          rw [this, Nat.mod_self]
      refine ⟨Φ ⟨q, ⟨len q - 1, by omega⟩⟩, ?_⟩
      rw [cycEdge, (hΦ_succ q _).2 (by dsimp; omega),
        hcyc2_apply, hcyc2_apply, hΨ_last, hΨ_0, ← hu_eq, ← hstep]
      exact hK_green _ _ (hRadj u) hu_new
  -- Show Z2 := I.filter (greenDeg cyc cyc2 · = 2) ⊆ Z.erase (cyc (zPos 0))!
  have hZ2_sub : I.filter (fun x => greenDeg cyc cyc2 x = 2) ⊆ Z.erase (cyc (zPos ⟨0, by omega⟩)) := by
    intro x hx
    have hxI : x ∈ I := (mem_filter.mp hx).1
    have hgx : greenDeg cyc cyc2 x = 2 := (mem_filter.mp hx).2
    refine mem_erase.mpr ⟨?_, ?_⟩
    · intro hx0; subst hx0
      have hlen0 : 3 ≤ len ⟨0, by omega⟩ := hlen_ge3 ⟨0, by omega⟩
      have hq0_0 : Φ ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ = 0 := by
        ext; simp [Φ, Φ_fn, hpref_zero]
      have hc0 : cyc2 0 = cyc (zPos ⟨0, by omega⟩) := by
        rw [← hq0_0, hcyc2_apply, hΨ_0]
        have : (⟨3 * 0, by omega⟩ : Fin (3 * k)) = 0 := rfl
        rw [this, hR0]
        exact hwRed_0 ⟨0, by omega⟩
      have hc1 : cyc2 1 = cyc (zPos ⟨0, by omega⟩ + 1) := by
        have hq0_1 : (1 : Fin n) = Φ ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩ := by
          rw [← zero_add (1 : Fin n), ← hq0_0]
          exact (hΦ_succ ⟨0, by omega⟩ ⟨0, by omega⟩).1 (show 0 + 1 < len ⟨0, by omega⟩ by omega)
        conv_lhs => rw [hq0_1]
        rw [hcyc2_apply, hΨ_1]
        have h1_eq : (⟨3 * 0 + 1, by omega⟩ : Fin (3 * k)) = 1 := Fin.ext h1_3k.symm
        rw [h1_eq, hR1]
        have h1_eq2 : (1 : Fin (3 * k)) = ⟨3 * (⟨0, by omega⟩ : Fin k).val + 1, by omega⟩ :=
          Fin.ext h1_3k
        rw [h1_eq2, hwRed_1]
      have hsym0 : cyc2.symm (cyc (zPos ⟨0, by omega⟩)) = 0 := by
        rw [← hc0, Equiv.symm_apply_apply]
      have hred0 : s(cyc (zPos ⟨0, by omega⟩), cyc2 (cyc2.symm (cyc (zPos ⟨0, by omega⟩)) + 1)) ∈
          cycEdges cyc := by
        rw [hsym0, zero_add, hc1, mem_cycEdges_iff]; left; simp
      unfold greenDeg at hgx
      rw [if_neg (not_not.mpr hred0)] at hgx
      split_ifs at hgx <;> omega
    · by_contra hx_notZ
      obtain ⟨⟨q, d⟩, hxd⟩ := Ψ.surjective x
      have hq3 := hlen_ge3 q
      have hd_ne0 : d.val ≠ 0 := by
        intro hd0
        apply hx_notZ
        have heq : d = ⟨0, by omega⟩ := Fin.ext hd0
        rw [← hxd, heq]
        change Ψ_fn ⟨q, ⟨0, by omega⟩⟩ ∈ Z
        rw [hΨ_0, hsIdx_eq, hwRed_0]; exact hzPos_mem _
      have hd_ne1 : d.val ≠ 1 := by
        intro hd1
        have heq : d = ⟨1, by omega⟩ := Fin.ext hd1
        have hw : x = wRed (cycR ⟨3 * q.val + 1, by omega⟩) := by
          rw [← hxd, heq]; exact hΨ_1 q
        have hmod : (cycR ⟨3 * q.val + 1, by omega⟩).val % 3 ≠ 0 := by
          cases hfw : fwd q
          · rw [(htIdx_eq q).2 hfw |>.1]; dsimp; omega
          · rw [(htIdx_eq q).1 hfw |>.1]; dsimp; omega
        exact hwRed_nonI _ hmod (hw ▸ hxI)
      have hlt_q : len q - 1 < len q := by omega
      have hd_nelast : d.val + 1 ≠ len q := by
        intro hdl
        have heq : d = ⟨len q - 1, hlt_q⟩ := Fin.ext (by dsimp; omega)
        have hw : x = wRed (cycR ⟨3 * q.val + 2, by omega⟩) := by
          rw [← hxd, heq]; exact hΨ_last q
        have hmod : (cycR ⟨3 * q.val + 2, by omega⟩).val % 3 ≠ 0 := by
          cases hfw : fwd q
          · rw [(htIdx_eq q).2 hfw |>.2]; dsimp; omega
          · rw [(htIdx_eq q).1 hfw |>.2]; dsimp; omega
        exact hwRed_nonI _ hmod (hw ▸ hxI)
      have hd_ge2 : 2 ≤ d.val := by omega
      have hd_lt : d.val + 1 < len q := by have := d.isLt; omega
      have hsym_x : cyc2.symm x = Φ ⟨q, d⟩ := by
        rw [← hxd]; simp [cyc2]
      have hprev_Φ : Φ ⟨q, d⟩ - 1 = Φ ⟨q, ⟨d.val - 1, by omega⟩⟩ := by
        have := (hΦ_succ q ⟨d.val - 1, by omega⟩).1 (by dsimp; omega)
        have heq : (⟨d.val - 1 + 1, by omega⟩ : Fin (len q)) = d := Fin.ext (by dsimp; omega)
        rw [heq] at this
        rw [← this, add_sub_cancel_right]
      have hnext_Φ : Φ ⟨q, d⟩ + 1 = Φ ⟨q, ⟨d.val + 1, hd_lt⟩⟩ := (hΦ_succ q d).1 hd_lt
      have hred_prev : s(x, cyc2 (cyc2.symm x - 1)) ∈ cycEdges cyc := by
        rw [hsym_x, hprev_Φ, hcyc2_apply, ← hxd]
        change s(Ψ_fn ⟨q, d⟩, Ψ_fn ⟨q, ⟨d.val - 1, by omega⟩⟩) ∈ cycEdges cyc
        simp only [Ψ_fn, hd_ne0, show d.val - 1 ≠ 0 by omega, ↓reduceDIte]
        cases hfw : fwd q
        · simp only [Bool.false_eq_true, ↓reduceIte, posOf]
          have hsub : Fin.ofNat n (len q - (d.val - 1)) = Fin.ofNat n (len q - d.val) + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]; congr 1; omega
          rw [hsub, ← add_assoc, mem_cycEdges_iff]; left; simp
        · simp only [↓reduceIte, posOf]
          have hadd : Fin.ofNat n d.val = Fin.ofNat n (d.val - 1) + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]; congr 1; omega
          rw [hadd, ← add_assoc, Sym2.eq_swap, mem_cycEdges_iff]; left; simp
      have hred_next : s(x, cyc2 (cyc2.symm x + 1)) ∈ cycEdges cyc := by
        rw [hsym_x, hnext_Φ, hcyc2_apply, ← hxd]
        change s(Ψ_fn ⟨q, d⟩, Ψ_fn ⟨q, ⟨d.val + 1, hd_lt⟩⟩) ∈ cycEdges cyc
        simp only [Ψ_fn, hd_ne0, show d.val + 1 ≠ 0 by omega, ↓reduceDIte]
        cases hfw : fwd q
        · simp only [Bool.false_eq_true, ↓reduceIte, posOf]
          have hsub : Fin.ofNat n (len q - d.val) = Fin.ofNat n (len q - (d.val + 1)) + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]; congr 1; omega
          rw [hsub, ← add_assoc, Sym2.eq_swap, mem_cycEdges_iff]; left; simp
        · simp only [↓reduceIte, posOf]
          have hadd : Fin.ofNat n (d.val + 1) = Fin.ofNat n d.val + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add]
          rw [hadd, ← add_assoc, mem_cycEdges_iff]; left; simp
      unfold greenDeg at hgx
      rw [if_neg (not_not.mpr hred_prev), if_neg (not_not.mpr hred_next)] at hgx
      omega
  exact ⟨cyc2, hcyc2_adj, hcyc2_new, hZ2_sub⟩

/-- **Thomassen Strong Induction Lemma (1997):**
Given a cycle `cyc` on `W`, a nonempty independent set `I`, and a green neighbor map `r`
from `W \ I` to `I` using no cycle edges, there exists a Hamiltonian cycle `cyc'` of
`auxGraph cyc I r` such that some `x ∈ I` uses **exacty one** green edge in `cyc'`. -/
theorem exists_hamCycle_with_greenDeg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (cyc : Fin n ≃ W) (I : Finset W) (hI_ne : I.Nonempty)
    (hI_indep : ∀ i : Fin n, ¬ (cyc i ∈ I ∧ cyc (i + 1) ∈ I))
    (r : W → W)
    (hr_mem : ∀ v : W, v ∉ I → r v ∈ I)
    (hr_noncyc : ∀ v : W, v ∉ I → s(v, r v) ∉ cycEdges cyc) :
    ∃ cyc' : Fin n ≃ W,
      (∀ i : Fin n, (auxGraph cyc I r).Adj (cyc' i) (cyc' (i + 1))) ∧
      ∃ x ∈ I, greenDeg cyc cyc' x = 1 := by
  classical
  let H0 := auxGraph cyc I r
  have hH0_cyc : ∀ i : Fin n, H0.Adj (cyc i) (cyc (i + 1)) :=
    auxGraph_cyc_adj hn cyc I r hr_mem
  have hH0_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ H0.Adj u v :=
    auxGraph_I_indep cyc I r hI_indep
  have hH0_out : ∀ u v : W, u ∉ I → v ∉ I → H0.Adj u v → s(u, v) ∈ cycEdges cyc :=
    auxGraph_out_sub cyc I r hr_mem
  have hH0_odd : ∀ v : W, v ∉ I → Odd (H0.degree v) := fun v hv => by
    rw [auxGraph_deg_outside hn cyc I r hr_mem hr_noncyc v hv]
    exact ⟨1, rfl⟩
  -- Strong induction on k = card {x ∈ I | greenDeg cyc cycB x = 2}
  have h_ind : ∀ k : ℕ, ∀ cycB : Fin n ≃ W,
      (∀ i : Fin n, H0.Adj (cycB i) (cycB (i + 1))) →
      (∃ i : Fin n, cycEdge cycB i ∉ cycEdges cyc) →
      (I.filter (fun x => greenDeg cyc cycB x = 2)).card = k →
      ∃ cyc' : Fin n ≃ W,
        (∀ i : Fin n, H0.Adj (cyc' i) (cyc' (i + 1))) ∧
        ∃ x ∈ I, greenDeg cyc cyc' x = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro cycB hcycB_adj hcycB_new hcardZ
      by_cases hex1 : ∃ x ∈ I, greenDeg cyc cycB x = 1
      · exact ⟨cycB, hcycB_adj, hex1⟩
      push Not at hex1
      set Z := I.filter (fun x => greenDeg cyc cycB x = 2) with hZ_def
      have hZ_sub : Z ⊆ I := filter_subset _ _
      have hI_deg02 : ∀ x ∈ I, greenDeg cyc cycB x = 0 ∨ greenDeg cyc cycB x = 2 := by
        intro x hx
        have hle := greenDeg_le_two cyc cycB x
        have hne1 := hex1 x hx
        omega
      -- Helper: any green edge s(u, v) in cycB has one endpoint in Z and the other outside I
      have hgreen_mem_Z : ∀ u v : W, s(u, v) ∈ cycEdges cycB → s(u, v) ∉ cycEdges cyc →
          (u ∈ Z ∧ v ∉ I ∧ r v = u) ∨ (v ∈ Z ∧ u ∉ I ∧ r u = v) := by
        intro u v hmem hnotcyc
        have hadj : H0.Adj u v := by
          rw [mem_cycEdges_iff] at hmem
          rcases hmem with rfl | rfl
          · simpa using hcycB_adj (cycB.symm u)
          · have := hcycB_adj (cycB.symm u - 1)
            simpa using this.symm
        have hmem_v : ∀ x y : W, s(x, y) ∈ cycEdges cycB → s(x, y) ∉ cycEdges cyc →
            x ∈ I → x ∈ Z := by
          intro x y hxy hnc hxI
          refine mem_filter.mpr ⟨hxI, ?_⟩
          rcases hI_deg02 x hxI with h0 | h2
          · exfalso
            rw [mem_cycEdges_iff] at hxy
            unfold greenDeg at h0
            rcases hxy with rfl | rfl
            · rw [if_pos hnc] at h0; split_ifs at h0 <;> omega
            · rw [if_pos hnc] at h0; split_ifs at h0 <;> omega
          · exact h2
        rcases hadj.2 with hc | ⟨hu, hru⟩ | ⟨hv, hrv⟩
        · exact absurd hc hnotcyc
        · right
          have hvI : v ∈ I := hru ▸ hr_mem u hu
          refine ⟨hmem_v v u (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hvI, hu, hru⟩
        · left
          have huI : u ∈ I := hrv ▸ hr_mem v hv
          exact ⟨hmem_v u v hmem hnotcyc huI, hv, hrv⟩
      -- Show Z is nonempty!
      have hZ_ne : Z.Nonempty := by
        obtain ⟨i0, hi0⟩ := hcycB_new
        have hmem : cycEdge cycB i0 ∈ cycEdges cycB := mem_image_of_mem _ (mem_univ i0)
        rcases hgreen_mem_Z (cycB i0) (cycB (i0 + 1)) hmem hi0 with ⟨huZ, _, _⟩ | ⟨hvZ, _, _⟩
        · exact ⟨cycB i0, huZ⟩
        · exact ⟨cycB (i0 + 1), hvZ⟩
      -- Helper: if v ∉ I is adjacent on cyc to some z ∈ Z, then v uses its green edge in cycB, so r v ∈ Z!
      have hadjZ_uses_green : ∀ v z : W, z ∈ Z → s(v, z) ∈ cycEdges cyc →
          v ∉ I ∧ s(v, r v) ∈ cycEdges cycB ∧ r v ∈ Z ∧ r v ≠ z := by
        intro v z hz hvc
        have hzI : z ∈ I := hZ_sub hz
        have hv_notI : v ∉ I := by
          intro hvI
          exact hH0_indep v hvI z hzI ((auxGraph_adj_iff hn cyc I r hr_mem v z).mpr (Or.inl hvc))
        have hno_vz : s(v, z) ∉ cycEdges cycB := by
          rw [Sym2.eq_swap]
          exact greenDeg_eq_two_no_red_edge cyc cycB z v (mem_filter.mp hz).2
            (by rwa [Sym2.eq_swap])
        -- v has 2 distinct neighbors in cycB, both in {cyc(i-1), cyc(i+1), r v}, and neither is z!
        let a := cycB (cycB.symm v - 1)
        let b := cycB (cycB.symm v + 1)
        have ha_adj : H0.Adj v a := by
          have := hcycB_adj (cycB.symm v - 1)
          simpa [a] using this.symm
        have hb_adj : H0.Adj v b := by
          have := hcycB_adj (cycB.symm v)
          simpa [b] using this
        have hab_ne : a ≠ b :=
          fun h => fin_sub_one_ne_add_one hn (cycB.symm v) (cycB.injective h)
        have hmem_3 : ∀ w : W, H0.Adj v w →
            w = cyc (cyc.symm v - 1) ∨ w = cyc (cyc.symm v + 1) ∨ w = r v := by
          intro w hw
          rcases hw.2 with hc | ⟨_, hrv⟩ | ⟨hw', hrw⟩
          · rw [mem_cycEdges_iff] at hc; tauto
          · exact Or.inr (Or.inr hrv.symm)
          · exact absurd (hrw ▸ hr_mem w hw') hv_notI
        have ha_ne_z : a ≠ z := fun h => hno_vz (by
          rw [← h, mem_cycEdges_iff]; exact Or.inr rfl)
        have hb_ne_z : b ≠ z := fun h => hno_vz (by
          rw [← h, mem_cycEdges_iff]; exact Or.inl rfl)
        have hz_eq : z = cyc (cyc.symm v + 1) ∨ z = cyc (cyc.symm v - 1) :=
          (mem_cycEdges_iff cyc v z).mp hvc
        have hgreen_in : s(v, r v) ∈ cycEdges cycB := by
          have ha3 := hmem_3 a ha_adj
          have hb3 := hmem_3 b hb_adj
          rcases hz_eq with rfl | rfl
          · rcases ha3 with ha1 | ha2 | ha3
            · rcases hb3 with hb1 | hb2 | hb3
              · exact absurd (ha1.trans hb1.symm) hab_ne
              · exact absurd hb2 hb_ne_z
              · rw [← hb3, mem_cycEdges_iff]; exact Or.inl rfl
            · exact absurd ha2 ha_ne_z
            · rw [← ha3, mem_cycEdges_iff]; exact Or.inr rfl
          · rcases ha3 with ha1 | ha2 | ha3
            · exact absurd ha1 ha_ne_z
            · rcases hb3 with hb1 | hb2 | hb3
              · exact absurd hb1 hb_ne_z
              · exact absurd (ha2.trans hb2.symm) hab_ne
              · rw [← hb3, mem_cycEdges_iff]; exact Or.inl rfl
            · rw [← ha3, mem_cycEdges_iff]; exact Or.inr rfl
        have hrvZ : r v ∈ Z := by
          rcases hgreen_mem_Z v (r v) hgreen_in (hr_noncyc v hv_notI) with ⟨h1, _, _⟩ | ⟨h2, _, _⟩
          · exact absurd (hZ_sub h1) hv_notI
          · exact h2
        have hrv_ne : r v ≠ z := fun h => hr_noncyc v hv_notI (h ▸ hvc)
        exact ⟨hv_notI, hgreen_in, hrvZ, hrv_ne⟩
      -- Show 2 ≤ k
      have hk2 : 2 ≤ k := by
        obtain ⟨z0, hz0⟩ := hZ_ne
        let v0 := cyc (cyc.symm z0 + 1)
        have hv0c : s(v0, z0) ∈ cycEdges cyc := by
          rw [Sym2.eq_swap, mem_cycEdges_iff]; exact Or.inl rfl
        obtain ⟨_, _, hrvZ, hrv_ne⟩ := hadjZ_uses_green v0 z0 hz0 hv0c
        have hsub2 : ({z0, r v0} : Finset W) ⊆ Z := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc2 : ({z0, r v0} : Finset W).card = 2 := by simp [hrv_ne.symm]
        have := Finset.card_le_card hsub2
        omega
      -- No vertex outside Z is adjacent on cyc to TWO distinct vertices of Z!
      have hno_dist2 : ∀ i : Fin n, ¬ (cyc (i - 1) ∈ Z ∧ cyc (i + 1) ∈ Z) := by
        intro i ⟨hm, hp⟩
        let v := cyc i
        have h1 : s(v, cyc (i - 1)) ∈ cycEdges cyc := by
          rw [mem_cycEdges_iff]; right; simp [v]
        have h2 : s(v, cyc (i + 1)) ∈ cycEdges cyc := by
          rw [mem_cycEdges_iff]; left; simp [v]
        have hv_notI : v ∉ I := (hadjZ_uses_green v (cyc (i - 1)) hm h1).1
        have hno1 : s(v, cyc (i - 1)) ∉ cycEdges cycB := by
          rw [Sym2.eq_swap]
          exact greenDeg_eq_two_no_red_edge cyc cycB _ v (mem_filter.mp hm).2 (by rwa [Sym2.eq_swap])
        have hno2 : s(v, cyc (i + 1)) ∉ cycEdges cycB := by
          rw [Sym2.eq_swap]
          exact greenDeg_eq_two_no_red_edge cyc cycB _ v (mem_filter.mp hp).2 (by rwa [Sym2.eq_swap])
        let a := cycB (cycB.symm v - 1)
        let b := cycB (cycB.symm v + 1)
        have hab_ne : a ≠ b :=
          fun h => fin_sub_one_ne_add_one hn (cycB.symm v) (cycB.injective h)
        have hmust_r : ∀ w : W, H0.Adj v w → s(v, w) ∈ cycEdges cycB → w = r v := by
          intro w hw hmemB
          rcases hw.2 with hc | ⟨_, hrv⟩ | ⟨hw', hrw⟩
          · rw [mem_cycEdges_iff] at hc
            simp only [v, Equiv.symm_apply_apply] at hc
            rcases hc with rfl | rfl
            · exact absurd hmemB hno2
            · exact absurd hmemB hno1
          · exact hrv.symm
          · exact absurd (hrw ▸ hr_mem w hw') hv_notI
        have ha_eq : a = r v := hmust_r a (by simpa [a] using (hcycB_adj (cycB.symm v - 1)).symm)
          (by rw [mem_cycEdges_iff]; exact Or.inr rfl)
        have hb_eq : b = r v := hmust_r b (by simpa [b] using hcycB_adj (cycB.symm v))
          (by rw [mem_cycEdges_iff]; exact Or.inl rfl)
        exact hab_ne (ha_eq.trans hb_eq.symm)
      -- Enumerate Z in cyclic order of cyc via Zpos.orderEmbOfFin
      let Zpos : Finset (Fin n) := univ.filter (fun i : Fin n => cyc i ∈ Z)
      have hZpos_card : Zpos.card = k := by
        rw [← hcardZ]
        refine Finset.card_bij (fun i _ => cyc i) (fun i hi => (mem_filter.mp hi).2)
          (fun a _ b _ h => cyc.injective h) ?_
        intro w hw
        exact ⟨cyc.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩, by simp⟩
      have : NeZero k := ⟨by omega⟩
      have : NeZero (3 * k) := ⟨by omega⟩
      let zPos : Fin k ↪o Fin n := Zpos.orderEmbOfFin hZpos_card
      have hzPos_mem : ∀ t : Fin k, cyc (zPos t) ∈ Z := fun t =>
        (mem_filter.mp (Finset.orderEmbOfFin_mem Zpos hZpos_card t)).2
      have hmem_Z_iff : ∀ i : Fin n, cyc i ∈ Z ↔ ∃ t : Fin k, zPos t = i := by
        intro i
        constructor
        · intro hi
          have hiZ : i ∈ (Zpos : Set (Fin n)) := mem_filter.mpr ⟨mem_univ _, hi⟩
          rw [← Finset.range_orderEmbOfFin Zpos hZpos_card] at hiZ
          obtain ⟨t, ht⟩ := Set.mem_range.mp hiZ
          exact ⟨t, ht⟩
        · rintro ⟨t, rfl⟩; exact hzPos_mem t
      -- Define circular gap between zPos t and zPos (t + 1)
      let gap : Fin k → ℕ := fun t =>
        if h : t.val + 1 < k then (zPos ⟨t.val + 1, h⟩).val - (zPos t).val
        else n + (zPos ⟨0, by omega⟩).val - (zPos t).val
      have h1k : (1 : Fin k).val = 1 := fin_val_one_of_gt (by omega)
      have hgap_pos : ∀ t : Fin k, 1 ≤ gap t := by
        intro t
        unfold gap
        split_ifs with h
        · have hlt : zPos t < zPos ⟨t.val + 1, h⟩ := zPos.strictMono (by
            change t.val < t.val + 1; omega)
          have hlt' : (zPos t).val < (zPos ⟨t.val + 1, h⟩).val := hlt
          omega
        · have := (zPos t).isLt; omega
      have hgap_le : ∀ t : Fin k, gap t < n := by
        intro t
        unfold gap
        split_ifs with h
        · have := (zPos ⟨t.val + 1, h⟩).isLt; omega
        · have hlt : zPos ⟨0, by omega⟩ < zPos t := zPos.strictMono (by
            change 0 < t.val; omega)
          have hlt' : (zPos ⟨0, by omega⟩).val < (zPos t).val := hlt
          omega
      have hzPos_add_gap : ∀ t : Fin k, zPos t + Fin.ofNat n (gap t) = zPos (t + 1) := by
        intro t
        have hgp := hgap_pos t
        have hgl := hgap_le t
        unfold gap
        split_ifs with h
        · have hstep : t + 1 = ⟨t.val + 1, h⟩ := by
            ext; simp [Fin.val_add, h1k, Nat.mod_eq_of_lt h]
          rw [hstep]
          have hlt : (zPos t).val < (zPos ⟨t.val + 1, h⟩).val :=
            zPos.strictMono (by change t.val < t.val + 1; omega)
          have hlt2 := (zPos ⟨t.val + 1, h⟩).isLt
          ext
          rw [Fin.val_add, fin_ofNat_val_lt _ (by omega), Nat.add_sub_cancel' (by omega),
            Nat.mod_eq_of_lt hlt2]
        · have htval : t.val = k - 1 := by have := t.isLt; omega
          have hstep : t + 1 = ⟨0, by omega⟩ := by
            ext
            simp only [Fin.val_add, h1k]
            rw [htval, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
          rw [hstep]
          have hlt : (zPos ⟨0, by omega⟩).val < (zPos t).val :=
            zPos.strictMono (by change 0 < t.val; have := t.isLt; omega)
          have hlt0 := (zPos ⟨0, by omega⟩).isLt
          have hltt := (zPos t).isLt
          ext
          rw [Fin.val_add, fin_ofNat_val_lt _ (by omega)]
          have hsum : (zPos t).val + (n + (zPos ⟨0, by omega⟩).val - (zPos t).val) =
              (zPos ⟨0, by omega⟩).val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt0]
      have hgap_ge3 : ∀ t : Fin k, 3 ≤ gap t := by
        intro t
        have h1 := hgap_pos t
        by_contra hlt
        have h12 : gap t = 1 ∨ gap t = 2 := by omega
        rcases h12 with h1' | h2'
        · have heq := hzPos_add_gap t
          rw [h1', fin_ofNat_one] at heq
          have hza : cyc (zPos t) ∈ I := hZ_sub (hzPos_mem t)
          have hzb : cyc (zPos t + 1) ∈ I := by rw [heq]; exact hZ_sub (hzPos_mem (t + 1))
          exact hI_indep (zPos t) ⟨hza, hzb⟩
        · have heq := hzPos_add_gap t
          rw [h2', show Fin.ofNat n 2 = 1 + 1 from fin_ofNat_add 1 1] at heq
          rw [← add_assoc] at heq
          have hzm : cyc ((zPos t + 1) - 1) ∈ Z := by simpa using hzPos_mem t
          have hzp : cyc ((zPos t + 1) + 1) ∈ Z := by rw [heq]; exact hzPos_mem (t + 1)
          exact hno_dist2 (zPos t + 1) ⟨hzm, hzp⟩
      -- Sum of gaps equals n
      have hsum_gap : ∑ t : Fin k, gap t = n := by
        have htele : ∀ m (hm : m < k),
            (∑ t ∈ univ.filter (fun t : Fin k => t.val < m), gap t) + (zPos ⟨0, by omega⟩).val =
              (zPos ⟨m, hm⟩).val := by
          intro m
          induction m with
          | zero =>
            intro _; simp
          | succ m ihm =>
            intro hm
            have hih := ihm (by omega)
            let tm : Fin k := ⟨m, by omega⟩
            have hsplit : univ.filter (fun t : Fin k => t.val < m + 1) =
                insert tm (univ.filter (fun t : Fin k => t.val < m)) := by
              ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, tm]; omega
            have hnot : tm ∉ univ.filter (fun t : Fin k => t.val < m) := by simp [tm]
            rw [hsplit, Finset.sum_insert hnot]
            have hgap_tm : gap tm = (zPos ⟨m + 1, hm⟩).val - (zPos tm).val := by
              simp [gap, tm, hm]
            have hlt : (zPos tm).val < (zPos ⟨m + 1, hm⟩).val :=
              zPos.strictMono (by change m < m + 1; omega)
            rw [hgap_tm]; dsimp only [tm] at hlt ⊢; omega
        let tlast : Fin k := ⟨k - 1, by omega⟩
        have hsplit : (univ : Finset (Fin k)) =
            insert tlast (univ.filter (fun t : Fin k => t.val < k - 1)) := by
          ext t; simp only [mem_univ, true_iff, mem_insert, mem_filter, true_and, Fin.ext_iff, tlast]
          have := t.isLt; omega
        have hnot : tlast ∉ univ.filter (fun t : Fin k => t.val < k - 1) := by simp [tlast]
        rw [hsplit, Finset.sum_insert hnot]
        have htl := htele (k - 1) (by omega)
        have hgap_last : gap tlast = n + (zPos ⟨0, by omega⟩).val - (zPos tlast).val := by
          have : ¬ tlast.val + 1 < k := by dsimp [tlast]; omega
          simp [gap, this]
        have hlt := (zPos tlast).isLt
        rw [hgap_last]; dsimp only [tlast] at hlt ⊢; omega
      -- posOf : (Σ t : Fin k, Fin (gap t)) → Fin n is injective!
      let posOf : (Σ t : Fin k, Fin (gap t)) → Fin n := fun p => zPos p.1 + Fin.ofNat n p.2.val
      have hposOf_val : ∀ (t : Fin k) (d : Fin (gap t)),
          (∀ ht : t.val + 1 < k, (posOf ⟨t, d⟩).val = (zPos t).val + d.val ∧
            (zPos t).val ≤ (posOf ⟨t, d⟩).val ∧ (posOf ⟨t, d⟩).val < (zPos ⟨t.val + 1, ht⟩).val) ∧
          (¬ t.val + 1 < k →
            ((zPos t).val + d.val < n → (posOf ⟨t, d⟩).val = (zPos t).val + d.val ∧
              (zPos t).val ≤ (posOf ⟨t, d⟩).val) ∧
            (n ≤ (zPos t).val + d.val → (posOf ⟨t, d⟩).val = (zPos t).val + d.val - n ∧
              (posOf ⟨t, d⟩).val < (zPos ⟨0, by omega⟩).val)) := by
        intro t d
        have hd_lt : d.val < gap t := d.isLt
        have hgl := hgap_le t
        have hd_n : d.val < n := by omega
        have hv : (posOf ⟨t, d⟩).val = ((zPos t).val + d.val) % n := by
          simp only [posOf, Fin.val_add, fin_ofNat_val_lt _ hd_n]
        constructor
        · intro ht
          have hgt : gap t = (zPos ⟨t.val + 1, ht⟩).val - (zPos t).val := by simp [gap, ht]
          have hlt := (zPos ⟨t.val + 1, ht⟩).isLt
          have hle : (zPos t).val < (zPos ⟨t.val + 1, ht⟩).val :=
            zPos.strictMono (by change t.val < t.val + 1; omega)
          rw [hv, Nat.mod_eq_of_lt (by omega)]
          omega
        · intro ht
          have hgt : gap t = n + (zPos ⟨0, by omega⟩).val - (zPos t).val := by simp [gap, ht]
          have hlt0 := (zPos ⟨0, by omega⟩).isLt
          have hltt := (zPos t).isLt
          constructor
          · intro hlt
            rw [hv, Nat.mod_eq_of_lt hlt]; omega
          · intro hge
            rw [hv, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
      have hposOf_inj : Function.Injective posOf := by
        rintro ⟨t1, d1⟩ ⟨t2, d2⟩ heq
        have hval := congrArg Fin.val heq
        have ht_eq : t1 = t2 := by
          by_contra hne
          have hord : ∀ a b : Fin k, a < b → (zPos a).val < (zPos b).val := fun a b h =>
            zPos.strictMono h
          have hcases : ∀ (a b : Fin k) (da : Fin (gap a)) (db : Fin (gap b)),
              a.val < b.val → (posOf ⟨a, da⟩).val ≠ (posOf ⟨b, db⟩).val := by
            intro a b da db hab hveq
            have ha_lt : a.val + 1 < k := by have := b.isLt; omega
            have ha_info := (hposOf_val a da).1 ha_lt
            have ha1_le_b : (zPos ⟨a.val + 1, ha_lt⟩).val ≤ (zPos b).val := by
              by_cases he : a.val + 1 = b.val
              · have : (⟨a.val + 1, ha_lt⟩ : Fin k) = b := Fin.ext he
                rw [this]
              · exact Nat.le_of_lt (hord ⟨a.val + 1, ha_lt⟩ b (by change a.val + 1 < b.val; omega))
            have h0_le_a : (zPos ⟨0, by omega⟩).val ≤ (zPos a).val := by
              by_cases ha0 : a.val = 0
              · have : (⟨0, by omega⟩ : Fin k) = a := Fin.ext ha0.symm
                rw [this]
              · exact Nat.le_of_lt (hord ⟨0, by omega⟩ a (by change 0 < a.val; omega))
            by_cases hb_lt : b.val + 1 < k
            · have hb_info := (hposOf_val b db).1 hb_lt
              omega
            · have hb_info := (hposOf_val b db).2 hb_lt
              by_cases hsum : (zPos b).val + db.val < n
              · have := hb_info.1 hsum; omega
              · have := hb_info.2 (by omega); omega
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hcases t1 t2 d1 d2 hlt hval
          · exact hcases t2 t1 d2 d1 hgt hval.symm
        subst ht_eq
        have hd_eq : d1 = d2 := by
          have hgl := hgap_le t1
          have h1 : Fin.ofNat n d1.val = Fin.ofNat n d2.val := add_left_cancel heq
          have hv := congrArg Fin.val h1
          rw [fin_ofNat_val_lt _ (by have := d1.isLt; omega),
              fin_ofNat_val_lt _ (by have := d2.isLt; omega)] at hv
          exact Fin.ext hv
        rw [hd_eq]
      have hposOf_bij : Function.Bijective posOf := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hposOf_inj, ?_⟩
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact hsum_gap
      -- Construct reduced graph K_red on Fin (3 * k)!
      let wRed : Fin (3 * k) → W := fun u =>
        let t : Fin k := ⟨u.val / 3, by omega⟩
        if u.val % 3 = 0 then cyc (posOf ⟨t, ⟨0, by have := hgap_ge3 t; omega⟩⟩)
        else if u.val % 3 = 1 then cyc (posOf ⟨t, ⟨1, by have := hgap_ge3 t; omega⟩⟩)
        else cyc (posOf ⟨t, ⟨gap t - 1, by have := hgap_ge3 t; omega⟩⟩)
      have hwRed_0 : ∀ t : Fin k, wRed ⟨3 * t.val, by omega⟩ = cyc (zPos t) := by
        intro t
        have hdiv : 3 * t.val / 3 = t.val := by omega
        have hmod : 3 * t.val % 3 = 0 := by omega
        simp [wRed, hdiv, posOf, fin_ofNat_zero]
      have hwRed_1 : ∀ t : Fin k, wRed ⟨3 * t.val + 1, by omega⟩ = cyc (zPos t + 1) := by
        intro t
        have hdiv : (3 * t.val + 1) / 3 = t.val := by omega
        have hmod : (3 * t.val + 1) % 3 = 1 := by omega
        dsimp only [wRed]
        simp only [hmod, one_ne_zero, ↓reduceIte, posOf, fin_ofNat_one]
        have ht_eq : (⟨(3 * t.val + 1) / 3, by omega⟩ : Fin k) = t := Fin.ext hdiv
        rw [ht_eq]
      have hwRed_2 : ∀ t : Fin k, wRed ⟨3 * t.val + 2, by omega⟩ = cyc (zPos (t + 1) - 1) := by
        intro t
        have hdiv : (3 * t.val + 2) / 3 = t.val := by omega
        have hmod : (3 * t.val + 2) % 3 = 2 := by omega
        have hge3 := hgap_ge3 t
        have heq : zPos t + Fin.ofNat n (gap t - 1) = zPos (t + 1) - 1 := by
          rw [← hzPos_add_gap t]
          have : Fin.ofNat n (gap t) = Fin.ofNat n (gap t - 1) + 1 := by
            rw [← fin_ofNat_one, ← fin_ofNat_add, Nat.sub_add_cancel (by omega)]
          rw [this, ← add_assoc, add_sub_cancel_right]
        dsimp only [wRed]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, posOf]
        have ht_eq : (⟨(3 * t.val + 2) / 3, by omega⟩ : Fin k) = t := Fin.ext hdiv
        rw [ht_eq, heq]
      -- Each non-I_red vertex u has wRed u ∉ I and r (wRed u) ∈ Z!
      let I_red : Finset (Fin (3 * k)) := univ.filter (fun u : Fin (3 * k) => u.val % 3 = 0)
      have hwRed_nonI : ∀ u : Fin (3 * k), u ∉ I_red →
          wRed u ∉ I ∧ s(wRed u, r (wRed u)) ∈ cycEdges cycB ∧ r (wRed u) ∈ Z ∧
          (u.val % 3 = 1 → r (wRed u) ≠ cyc (zPos ⟨u.val / 3, by omega⟩)) ∧
          (u.val % 3 = 2 → r (wRed u) ≠ cyc (zPos (⟨u.val / 3, by omega⟩ + 1))) := by
        intro u hu
        have hmod : u.val % 3 ≠ 0 := by simpa [I_red] using hu
        let t : Fin k := ⟨u.val / 3, by omega⟩
        have h12 : u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
        rcases h12 with hm1 | hm2
        · have hu_eq : u = ⟨3 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hw : wRed u = cyc (zPos t + 1) := by rw [hu_eq, hwRed_1]
          have hred : s(wRed u, cyc (zPos t)) ∈ cycEdges cyc := by
            rw [hw, Sym2.eq_swap, mem_cycEdges_iff]; left; simp
          obtain ⟨h1, h2, h3, h4⟩ := hadjZ_uses_green (wRed u) (cyc (zPos t)) (hzPos_mem t) hred
          exact ⟨h1, h2, h3, fun _ => h4, fun h => by omega⟩
        · have hu_eq : u = ⟨3 * t.val + 2, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hw : wRed u = cyc (zPos (t + 1) - 1) := by rw [hu_eq, hwRed_2]
          have hred : s(wRed u, cyc (zPos (t + 1))) ∈ cycEdges cyc := by
            rw [hw, Sym2.eq_swap, mem_cycEdges_iff]; right; simp
          obtain ⟨h1, h2, h3, h4⟩ := hadjZ_uses_green (wRed u) (cyc (zPos (t + 1))) (hzPos_mem (t + 1)) hred
          exact ⟨h1, h2, h3, fun h => by omega, fun _ => h4⟩
      -- Define green neighbor map rRed : Fin (3 * k) → Fin (3 * k)
      let rRed : Fin (3 * k) → Fin (3 * k) := fun u =>
        if hu : u ∉ I_red then
          let t : Fin k := ((hmem_Z_iff (cyc.symm (r (wRed u)))).mp (by
            simpa using (hwRed_nonI u hu).2.2.1)).choose
          ⟨3 * t.val, by omega⟩
        else 0
      have hrRed_spec : ∀ u : Fin (3 * k), u ∉ I_red →
          rRed u ∈ I_red ∧ wRed (rRed u) = r (wRed u) := by
        intro u hu
        have hr_eq : rRed u = ⟨3 * (((hmem_Z_iff (cyc.symm (r (wRed u)))).mp (by
            simpa using (hwRed_nonI u hu).2.2.1)).choose).val, by omega⟩ := by
          dsimp only [rRed]; rw [dif_pos hu]
        rw [hr_eq]
        refine ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
        rw [hwRed_0, ((hmem_Z_iff (cyc.symm (r (wRed u)))).mp (by
          simpa using (hwRed_nonI u hu).2.2.1)).choose_spec, Equiv.apply_symm_apply]
      have h1_3k : (1 : Fin (3 * k)).val = 1 := fin_val_one_of_gt (by omega)
      have hrRed_noncyc : ∀ u : Fin (3 * k), u ∉ I_red →
          s(u, rRed u) ∉ cycEdges (Equiv.refl (Fin (3 * k))) := by
        intro u hu hmem
        rw [mem_cycEdges_iff] at hmem
        simp only [Equiv.refl_apply, Equiv.refl_symm] at hmem
        have hmod : u.val % 3 ≠ 0 := by simpa [I_red] using hu
        have hrmod : (rRed u).val % 3 = 0 := (mem_filter.mp (hrRed_spec u hu).1).2
        have hw_eq : wRed (rRed u) = r (wRed u) := (hrRed_spec u hu).2
        let t : Fin k := ⟨u.val / 3, by omega⟩
        have hult := u.isLt
        have h12 : u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
        rcases h12 with hm1 | hm2
        · rcases hmem with hplus | hminus
          · have hmod2 : (u + 1).val % 3 = 2 := by
              have hlt : u.val + 1 < 3 * k := by omega
              rw [Fin.val_add, h1_3k, Nat.mod_eq_of_lt hlt]; omega
            rw [hplus] at hrmod; omega
          · have hum : u - 1 = ⟨3 * t.val, by omega⟩ := by
              have hu_pos : u ≠ 0 := fun h => by rw [h] at hm1; simp at hm1
              ext
              rw [Fin.val_sub_one_of_ne_zero hu_pos]
              dsimp [t]; omega
            rw [hminus, hum, hwRed_0] at hw_eq
            exact (hwRed_nonI u hu).2.2.2.1 hm1 hw_eq.symm
        · rcases hmem with hplus | hminus
          · have hup : u + 1 = ⟨3 * (t + 1).val, by have := (t + 1).isLt; omega⟩ := by
              by_cases htl : t.val + 1 < k
              · have ht1 : (t + 1).val = t.val + 1 := by
                  simp [Fin.val_add, h1k, Nat.mod_eq_of_lt htl]
                have hlt : u.val + 1 < 3 * k := by dsimp [t] at htl; omega
                ext
                rw [Fin.val_add, h1_3k, Nat.mod_eq_of_lt hlt]
                dsimp only
                rw [ht1]
                dsimp [t]; omega
              · have ht_last : t.val = k - 1 := by have := t.isLt; omega
                have ht1 : (t + 1).val = 0 := by
                  simp [Fin.val_add, h1k, ht_last, Nat.sub_add_cancel (by omega : 1 ≤ k)]
                have hu_last : u.val = 3 * k - 1 := by dsimp [t] at ht_last; omega
                ext; simp [Fin.val_add, h1_3k, ht1, hu_last, Nat.sub_add_cancel (by omega : 1 ≤ 3 * k)]
            rw [hplus, hup, hwRed_0] at hw_eq
            exact (hwRed_nonI u hu).2.2.2.2 hm2 hw_eq.symm
          · have hmod1 : (u - 1).val % 3 = 1 := by
              have hu_pos : u ≠ 0 := fun h => by rw [h] at hm2; simp at hm2
              rw [Fin.val_sub_one_of_ne_zero hu_pos]; omega
            rw [hminus] at hrmod; omega
      -- Apply Module 2 (Thomason Lollipop) to K_red!
      let K_red := auxGraph (Equiv.refl (Fin (3 * k))) I_red rRed
      have hI_red_indep : ∀ u : Fin (3 * k), ¬ (u ∈ I_red ∧ u + 1 ∈ I_red) := by
        intro u ⟨h1, h2⟩
        have hm1 : u.val % 3 = 0 := (mem_filter.mp h1).2
        have hm2 : (u + 1).val % 3 = 0 := (mem_filter.mp h2).2
        have hlt : u.val + 1 < 3 * k := by have := u.isLt; omega
        rw [Fin.val_add, h1_3k, Nat.mod_eq_of_lt hlt] at hm2
        omega
      have hK_cyc : ∀ u : Fin (3 * k), K_red.Adj u (u + 1) :=
        auxGraph_cyc_adj (by omega) (Equiv.refl _) I_red rRed (fun u hu => (hrRed_spec u hu).1)
      have hK_indep : ∀ u ∈ I_red, ∀ v ∈ I_red, ¬ K_red.Adj u v :=
        auxGraph_I_indep (Equiv.refl _) I_red rRed hI_red_indep
      have hK_odd : ∀ u : Fin (3 * k), u ∉ I_red → Odd (K_red.degree u) := fun u hu => by
        rw [auxGraph_deg_outside (by omega) (Equiv.refl _) I_red rRed
          (fun v hv => (hrRed_spec v hv).1) hrRed_noncyc u hu]
        exact ⟨1, rfl⟩
      have hK_out : ∀ u v : Fin (3 * k), u ∉ I_red → v ∉ I_red → K_red.Adj u v →
          s(u, v) ∈ cycEdges (Equiv.refl (Fin (3 * k))) :=
        auxGraph_out_sub (Equiv.refl _) I_red rRed (fun v hv => (hrRed_spec v hv).1)
      have h0_red : (0 : Fin (3 * k)) ∈ I_red := mem_filter.mpr ⟨mem_univ _, by simp⟩
      obtain ⟨cycR, hR0, hR1, hRne, hRadj⟩ := exists_second_hamCycle_of_indep_odd
        (by omega : 3 ≤ 3 * k) K_red (Equiv.refl (Fin (3 * k))) I_red
        hK_cyc hK_indep hK_odd hK_out h0_red
      have hR_new : ∃ u : Fin (3 * k), cycEdge cycR u ∉ cycEdges (Equiv.refl (Fin (3 * k))) :=
        hamCycle_ne_has_new_edge (by omega) (Equiv.refl _) cycR hR0 hR1 hRne
      have hR_segs : ∀ t : Fin k,
          s((⟨3 * t.val + 1, by omega⟩ : Fin (3 * k)), ⟨3 * t.val + 2, by omega⟩) ∈ cycEdges cycR := by
        intro t
        have hstep : (⟨3 * t.val + 1, by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * t.val + 2, by omega⟩ := by
          ext; simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 3 * t.val + 1 + 1 < 3 * k)]
        have hnot1 : (⟨3 * t.val + 1, by omega⟩ : Fin (3 * k)) ∉ I_red := by simp [I_red]
        have hnot2 : (⟨3 * t.val + 1, by omega⟩ : Fin (3 * k)) + 1 ∉ I_red := by
          rw [hstep]; simp [I_red]
        have := hamCycle_contains_all_outside_I_edges (by omega) K_red (Equiv.refl _) cycR I_red
          hK_indep hK_cyc hRadj hK_out ⟨3 * t.val + 1, by omega⟩ hnot1 hnot2
        simpa [cycEdge, hstep] using this
      -- Prove the exact 3-periodic structure of cycR!
      have hR_per : ∀ q (hq : q < k),
          (cycR ⟨3 * q, by omega⟩).val % 3 = 0 ∧
          ∃ t : Fin k,
            (cycR ⟨3 * q + 1, by omega⟩ = ⟨3 * t.val + 1, by omega⟩ ∧
             cycR ⟨3 * q + 2, by omega⟩ = ⟨3 * t.val + 2, by omega⟩) ∨
            (cycR ⟨3 * q + 1, by omega⟩ = ⟨3 * t.val + 2, by omega⟩ ∧
             cycR ⟨3 * q + 2, by omega⟩ = ⟨3 * t.val + 1, by omega⟩) := by
        intro q
        induction q with
        | zero =>
          intro _
          have h0' : cycR ⟨0, by omega⟩ = 0 := hR0
          have h1' : cycR ⟨1, by omega⟩ = 1 := by
            have : (⟨1, by omega⟩ : Fin (3 * k)) = 1 := Fin.ext h1_3k.symm
            rw [this]; exact hR1
          have hseg0 := hR_segs ⟨0, by omega⟩
          rw [mem_cycEdges_iff] at hseg0
          have hsym1 : cycR.symm ⟨1, by omega⟩ = 1 := by
            have h1eq : (⟨1, by omega⟩ : Fin (3 * k)) = 1 := Fin.ext h1_3k.symm
            have hR1' : cycR 1 = 1 := hR1
            rw [h1eq]
            conv_lhs => rw [← hR1']
            exact Equiv.symm_apply_apply cycR 1
          have h2' : cycR ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
            simp only [Nat.mul_zero, Nat.zero_add, hsym1, sub_self] at hseg0
            rcases hseg0 with h12 | h12
            · have h2eq : (1 : Fin (3 * k)) + 1 = ⟨2, by omega⟩ := by
                ext; simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 2 < 3 * k)]
              rw [h2eq] at h12; exact h12.symm
            · exfalso
              rw [hR0] at h12
              have := congrArg Fin.val h12; dsimp at this; omega
          refine ⟨by change (cycR 0).val % 3 = 0; rw [hR0]; rfl, ⟨0, by omega⟩, Or.inl ⟨?_, h2'⟩⟩
          rw [h1']; exact Fin.ext h1_3k
        | succ q ihq =>
          intro hq
          obtain ⟨_, tprev, hprev⟩ := ihq (by omega)
          have hstep_prev : (⟨3 * q + 2, by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * (q + 1), by omega⟩ := by
            ext; simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 3 * q + 2 + 1 < 3 * k)]; omega
          have hadj_q : K_red.Adj (cycR ⟨3 * q + 2, by omega⟩) (cycR ⟨3 * (q + 1), by omega⟩) := by
            rw [← hstep_prev]; exact hRadj ⟨3 * q + 2, by omega⟩
          have hne_partner : cycR ⟨3 * (q + 1), by omega⟩ ≠ cycR ⟨3 * q + 1, by omega⟩ := by
            intro h
            have := congrArg Fin.val (cycR.injective h); dsimp at this; omega
          have hmemI : cycR ⟨3 * (q + 1), by omega⟩ ∈ I_red := by
            by_contra hnotI
            have hnot2 : cycR ⟨3 * q + 2, by omega⟩ ∉ I_red := by
              rcases hprev with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h2]; simp [I_red])
            have hc := hK_out _ _ hnot2 hnotI hadj_q
            rw [mem_cycEdges_iff] at hc
            simp only [Equiv.refl_apply, Equiv.refl_symm] at hc
            rcases hprev with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h2] at hc
              rcases hc with heq | heq
              · apply hnotI
                have : ((⟨3 * tprev.val + 2, by omega⟩ : Fin (3 * k)) + 1).val % 3 = 0 := by
                  rw [Fin.val_add, h1_3k]
                  by_cases hlt : 3 * tprev.val + 2 + 1 < 3 * k
                  · rw [Nat.mod_eq_of_lt hlt]; omega
                  · have : 3 * tprev.val + 2 + 1 = 3 * k := by omega
                    rw [this, Nat.mod_self]
                exact mem_filter.mpr ⟨mem_univ _, by rwa [heq]⟩
              · apply hne_partner
                rw [heq, h1]
                ext
                rw [Fin.val_sub_one_of_ne_zero (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
                dsimp
            · rw [h2] at hc
              rcases hc with heq | heq
              · apply hne_partner
                rw [heq, h1]
                ext
                simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 3 * tprev.val + 1 + 1 < 3 * k)]
              · apply hnotI
                have : ((⟨3 * tprev.val + 1, by omega⟩ : Fin (3 * k)) - 1).val % 3 = 0 := by
                  rw [Fin.val_sub_one_of_ne_zero (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
                  dsimp; omega
                exact mem_filter.mpr ⟨mem_univ _, by rwa [heq]⟩
          -- Step 2: cycR (3*(q+1) + 1) ∉ I_red, and cycR (3*(q+1) + 2) is its segment partner!
          have hstep1 : (⟨3 * (q + 1), by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * (q + 1) + 1, by omega⟩ := by
            ext; simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 3 * (q + 1) + 1 < 3 * k)]
          have hstep2 : (⟨3 * (q + 1) + 1, by omega⟩ : Fin (3 * k)) + 1 = ⟨3 * (q + 1) + 2, by omega⟩ := by
            ext; simp [Fin.val_add, h1_3k, Nat.mod_eq_of_lt (by omega : 3 * (q + 1) + 1 + 1 < 3 * k)]
          have hadj1 : K_red.Adj (cycR ⟨3 * (q + 1), by omega⟩) (cycR ⟨3 * (q + 1) + 1, by omega⟩) := by
            rw [← hstep1]; exact hRadj ⟨3 * (q + 1), by omega⟩
          have h1_notI : cycR ⟨3 * (q + 1) + 1, by omega⟩ ∉ I_red := fun h =>
            hK_indep _ hmemI _ h hadj1
          have h1_mod : (cycR ⟨3 * (q + 1) + 1, by omega⟩).val % 3 ≠ 0 := by
            simpa [I_red] using h1_notI
          let t : Fin k := ⟨(cycR ⟨3 * (q + 1) + 1, by omega⟩).val / 3, by omega⟩
          have hseg := hR_segs t
          have hsym_eq : cycR.symm (cycR ⟨3 * (q + 1) + 1, by omega⟩) = ⟨3 * (q + 1) + 1, by omega⟩ :=
            Equiv.symm_apply_apply cycR _
          have hsub1 : (⟨3 * (q + 1) + 1, by omega⟩ : Fin (3 * k)) - 1 = ⟨3 * (q + 1), by omega⟩ := by
            rw [← hstep1, add_sub_cancel_right]
          refine ⟨(mem_filter.mp hmemI).2, t, ?_⟩
          have h12 : (cycR ⟨3 * (q + 1) + 1, by omega⟩).val % 3 = 1 ∨
              (cycR ⟨3 * (q + 1) + 1, by omega⟩).val % 3 = 2 := by omega
          rcases h12 with hm1 | hm2
          · left
            have heq1 : cycR ⟨3 * (q + 1) + 1, by omega⟩ = ⟨3 * t.val + 1, by omega⟩ :=
              Fin.ext (by dsimp [t]; omega)
            rw [mem_cycEdges_iff, ← heq1, hsym_eq, hstep2, hsub1] at hseg
            rcases hseg with h2 | h2
            · exact ⟨heq1, h2.symm⟩
            · exfalso
              have hm0 := (mem_filter.mp hmemI).2
              rw [← h2] at hm0; dsimp at hm0; omega
          · right
            have heq1 : cycR ⟨3 * (q + 1) + 1, by omega⟩ = ⟨3 * t.val + 2, by omega⟩ :=
              Fin.ext (by dsimp [t]; omega)
            rw [Sym2.eq_swap, mem_cycEdges_iff, ← heq1, hsym_eq, hstep2, hsub1] at hseg
            rcases hseg with h2 | h2
            · exact ⟨heq1, h2.symm⟩
            · exfalso
              have hm0 := (mem_filter.mp hmemI).2
              rw [← h2] at hm0; dsimp at hm0; omega
      -- Lift K_red edges back to H0 and invoke block_lift_reduce!
      have hK_to_H0 : ∀ u v : Fin (3 * k), K_red.Adj u v →
          (u.val % 3 = 0 ∨ v.val % 3 = 0) → H0.Adj (wRed u) (wRed v) := by
        intro u v hadj htouch
        have hdir : ∀ a b : Fin (3 * k), K_red.Adj a b → a.val % 3 = 0 → H0.Adj (wRed a) (wRed b) := by
          intro a b hab ha_mod
          have haI : a ∈ I_red := mem_filter.mpr ⟨mem_univ _, ha_mod⟩
          have hb_notI : b ∉ I_red := fun hb => hK_indep a haI b hb hab
          rcases hab.2 with hc | ⟨ha', _⟩ | ⟨_, hrb⟩
          · rw [mem_cycEdges_iff] at hc
            simp only [Equiv.refl_apply, Equiv.refl_symm] at hc
            obtain ⟨ta, ha_eq⟩ : ∃ ta : Fin k, a = ⟨3 * ta.val, by omega⟩ :=
              ⟨⟨a.val / 3, by omega⟩, Fin.ext (by dsimp; omega)⟩
            rcases hc with rfl | rfl
            · have hb_eq : a + 1 = ⟨3 * ta.val + 1, by omega⟩ := by
                rw [ha_eq]; ext
                simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 * ta.val + 1 < 3 * k)]
              rw [hb_eq, ha_eq, hwRed_0, hwRed_1]
              exact hH0_cyc (zPos ta)
            · have hb_eq : a - 1 = ⟨3 * (ta - 1).val + 2, by omega⟩ := by
                have hadd : (⟨3 * (ta - 1).val + 2, by omega⟩ : Fin (3 * k)) + 1 = a := by
                  rw [ha_eq]
                  by_cases hta0 : ta.val = 0
                  · have hta_eq : ta = 0 := Fin.ext hta0
                    have hsub : (ta - 1).val = k - 1 := by
                      rw [hta_eq, zero_sub, Fin.val_neg', h1k, Nat.mod_eq_of_lt (by omega)]
                    have h3k : 3 * (k - 1) + 2 + 1 = 3 * k := by omega
                    ext; simp only [Fin.val_add, h1_3k, hsub, hta0, mul_zero]
                    rw [h3k, Nat.mod_self]
                  · have hsub : (ta - 1).val = ta.val - 1 :=
                      Fin.val_sub_one_of_ne_zero (fun h => hta0 (by rw [h]; rfl))
                    ext; simp [Fin.val_add, hsub, Nat.mod_eq_of_lt (by omega : 3 * (ta.val - 1) + 2 + 1 < 3 * k)]
                    omega
                rw [← hadd, add_sub_cancel_right]
              rw [hb_eq, ha_eq, hwRed_0, hwRed_2, sub_add_cancel]
              have := hH0_cyc (zPos ta - 1)
              simpa using this.symm
          · exact absurd haI ha'
          · rw [← hrb, (hrRed_spec b hb_notI).2]
            exact ((auxGraph_adj_iff hn cyc I r hr_mem _ _).mpr
              (Or.inr (Or.inr ⟨(hwRed_nonI b hb_notI).1, rfl⟩)))
        rcases htouch with huI | hvI
        · exact hdir u v hadj huI
        · exact (hdir v u hadj.symm hvI).symm
      have hK_green : ∀ a b : Fin (3 * k), K_red.Adj a b →
          s(a, b) ∉ cycEdges (Equiv.refl (Fin (3 * k))) → s(wRed a, wRed b) ∉ cycEdges cyc := by
        intro a b hab hnc
        rcases hab.2 with hc | ⟨ha', hrb⟩ | ⟨hb', hra⟩
        · exact absurd hc hnc
        · rw [← hrb, (hrRed_spec a ha').2]; exact hr_noncyc _ (hwRed_nonI a ha').1
        · rw [← hra, (hrRed_spec b hb').2, Sym2.eq_swap]; exact hr_noncyc _ (hwRed_nonI b hb').1
      obtain ⟨cyc2, hcyc2_adj, hcyc2_new, hZ2_sub⟩ := block_lift_reduce hn cyc I r hr_mem Z k hk2
        zPos hzPos_mem gap hgap_ge3 hsum_gap hzPos_add_gap hposOf_inj
        wRed hwRed_0 hwRed_1 hwRed_2
        (fun u hu => (hwRed_nonI u (fun hmem => hu (mem_filter.mp hmem).2)).1)
        K_red hK_to_H0 hK_green cycR hR0 hR1 hRadj hR_new hR_per
      have hcard_lt : (I.filter (fun x => greenDeg cyc cyc2 x = 2)).card < k := by
        have hle := Finset.card_le_card hZ2_sub
        have her := card_erase_add_one (hzPos_mem ⟨0, by omega⟩)
        omega
      exact ih _ hcard_lt cyc2 hcyc2_adj hcyc2_new rfl
  -- Base step: obtain an initial Hamiltonian cycle cyc1 ≠ cyc of H0 via Module 2!
  obtain ⟨x0, hx0⟩ := hI_ne
  let shift : Fin n := cyc.symm x0
  let cycRot : Fin n ≃ W :=
    { toFun := fun i => cyc (i + shift)
      invFun := fun w => cyc.symm w - shift
      left_inv := fun i => by simp
      right_inv := fun w => by simp }
  have hcycEdges_rot : cycEdges cycRot = cycEdges cyc := by
    ext e
    simp only [cycEdges, mem_image, mem_univ, true_and, cycEdge, cycRot, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + shift, by rw [add_right_comm]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i - shift, by rw [sub_add_cancel, add_right_comm, sub_add_cancel]⟩
  have hrot_adj : ∀ i : Fin n, H0.Adj (cycRot i) (cycRot (i + 1)) := by
    intro i
    change H0.Adj (cyc (i + shift)) (cyc (i + 1 + shift))
    rw [add_right_comm]
    exact hH0_cyc (i + shift)
  have hrot_out : ∀ u v : W, u ∉ I → v ∉ I → H0.Adj u v → s(u, v) ∈ cycEdges cycRot := by
    rw [hcycEdges_rot]; exact hH0_out
  have hrot_0 : cycRot 0 ∈ I := by
    change cyc (0 + shift) ∈ I
    simpa [shift] using hx0
  obtain ⟨cyc1, h1_0, h1_1, h1_ne, h1_adj⟩ :=
    exists_second_hamCycle_of_indep_odd hn H0 cycRot I hrot_adj hH0_indep hH0_odd hrot_out hrot_0
  have h1_new : ∃ i : Fin n, cycEdge cyc1 i ∉ cycEdges cyc := by
    rw [← hcycEdges_rot]
    exact hamCycle_ne_has_new_edge hn cycRot cyc1 h1_0 h1_1 h1_ne
  exact h_ind _ cyc1 h1_adj h1_new rfl

end ThomassenStrongInd

namespace ThomassenLift

open Finset SimpleGraph

section WalkHelpers

variable {V : Type*} {G : SimpleGraph V}

lemma walk_support_adj {a b : V} (p : G.Walk a b) :
    ∀ k (hk : k + 1 < p.support.length), G.Adj p.support[k] p.support[k + 1] := by
  induction p with
  | nil => intro k hk; simp at hk
  | cons h q ih =>
    intro k hk
    cases k with
    | zero =>
      cases q with
      | nil => exact h
      | cons _ _ => exact h
    | succ k' =>
      exact ih k' (by simpa using hk)

lemma walk_support_head {a b : V} (p : G.Walk a b) :
    p.support.head p.support_ne_nil = a := by
  cases p <;> rfl

lemma walk_support_getLast {a b : V} (p : G.Walk a b) :
    p.support.getLast p.support_ne_nil = b := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simpa [SimpleGraph.Walk.support_cons] using ih

lemma walk_support_comp {a b : V} (p : G.Walk a b) :
    ∀ z ∈ p.support, G.connectedComponentMk z = G.connectedComponentMk a := by
  induction p with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | cons h q ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact (ih z hz).trans (SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons h .nil⟩).symm

lemma walk_getVert_eq_support {a b : V} (p : G.Walk a b) :
    ∀ k (hk : k < p.support.length), p.getVert k = p.support[k] := by
  induction p with
  | nil =>
    intro k hk
    simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | cons _ q ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      simpa using ih k' (by simpa using hk)

lemma walk_edges_eq_finRange {a b : V} (p : G.Walk a b) :
    p.edges = (List.finRange p.length).map (fun i => s(p.getVert i.val, p.getVert (i.val + 1))) := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.edges_cons, List.finRange_succ,
      List.map_cons, List.map_map, Function.comp_def, Fin.val_zero, zero_add, Fin.val_succ,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
    rw [ih]

lemma walk_mem_edges_iff_exists_getVert {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ k, ∃ (_ : k < p.length), e = s(p.getVert k, p.getVert (k + 1)) := by
  rw [walk_edges_eq_finRange, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩

/-- Build a walk from head `a`, tail `xs`, and closing vertex `b`. -/
def listToWalk : ∀ (a : V) (xs : List V) (b : V),
    (xs = [] → G.Adj a b) →
    (∀ y rest, xs = y :: rest → G.Adj a y ∧ G.Adj ((y :: rest).getLast (List.cons_ne_nil _ _)) b) →
    (∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1]) →
    G.Walk a b
  | a, [], b, h0, _, _ => SimpleGraph.Walk.cons (h0 rfl) SimpleGraph.Walk.nil
  | a, y :: rest, b, _, hne, hstep =>
    SimpleGraph.Walk.cons (hne y rest rfl).1
      (listToWalk y rest b
        (fun hr => by subst hr; exact (hne y [] rfl).2)
        (fun z zs hr => by
          subst hr
          exact ⟨hstep 0 (by simp), by simpa using (hne y (z :: zs) rfl).2⟩)
        (fun i hi => hstep (i + 1) (by simpa using hi)))

lemma listToWalk_length : ∀ (a : V) (xs : List V) (b : V)
    (h0 : xs = [] → G.Adj a b)
    (hne : ∀ y rest, xs = y :: rest → G.Adj a y ∧ G.Adj ((y :: rest).getLast (List.cons_ne_nil _ _)) b)
    (hstep : ∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1]),
    (listToWalk a xs b h0 hne hstep).length = xs.length + 1
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, _, _, _, _ => by
    simp only [listToWalk, SimpleGraph.Walk.length_cons, List.length_cons]
    rw [listToWalk_length]

lemma listToWalk_support : ∀ (a : V) (xs : List V) (b : V)
    (h0 : xs = [] → G.Adj a b)
    (hne : ∀ y rest, xs = y :: rest → G.Adj a y ∧ G.Adj ((y :: rest).getLast (List.cons_ne_nil _ _)) b)
    (hstep : ∀ i (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1]),
    (listToWalk a xs b h0 hne hstep).support = (a :: xs) ++ [b]
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, _, _, _, _ => by
    simp only [listToWalk, SimpleGraph.Walk.support_cons, List.cons_append]
    rw [listToWalk_support]; rfl

/-- Any `Nodup` list `L` of length `≥ 3` with cyclic adjacency gives a `SimpleGraph.Walk.IsCycle`
of length `L.length`. -/
lemma exists_cycle_of_list (L : List V) (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i (hi : i < L.length), G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = L.length := by
  cases L with
  | nil => simp at hlen
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    have hlast : G.Adj ((a :: t).getLast hne) a := by
      have h1 := hadj ((a :: t).length - 1) (by omega)
      have hmod : ((a :: t).length - 1 + 1) % (a :: t).length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hget : (a :: t).getLast hne = (a :: t)[(a :: t).length - 1]'(by omega) :=
        List.getLast_eq_getElem hne
      rw [hget]
      simpa [hmod] using h1
    have hstep : ∀ i (hi : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1] := by
      intro i hi
      have h1 := hadj i (by omega)
      have heq : (a :: t)[(i + 1) % (a :: t).length]'(Nat.mod_lt _ (by omega)) = (a :: t)[i + 1] := by
        congr 1; exact Nat.mod_eq_of_lt hi
      rwa [heq] at h1
    let w : G.Walk a a := listToWalk a t a
      (fun ht => by subst ht; simp at hlast)
      (fun y rest ht => by
        subst ht
        exact ⟨hstep 0 (by simp), by simpa using hlast⟩)
      (fun i hi => hstep (i + 1) (by simpa using hi))
    have hw_len : w.length = (a :: t).length := listToWalk_length a t a _ _ _
    have hw_sup : w.support = (a :: t) ++ [a] := listToWalk_support a t a _ _ _
    have hw_ne : w ≠ SimpleGraph.Walk.nil := by
      intro h; rw [h] at hw_len; simp at hw_len
    have hw_tail_nodup : w.support.tail.Nodup := by
      rw [hw_sup]
      simp only [List.cons_append, List.tail_cons, List.nodup_append, List.nodup_singleton,
        List.mem_singleton, true_and]
      rw [List.nodup_cons] at hnodup
      exact ⟨hnodup.2, fun x hx y hy => by subst hy; exact fun heq => hnodup.1 (heq ▸ hx)⟩
    have hw_get : ∀ i (hi : i < (a :: t).length), w.getVert i = (a :: t)[i] := by
      intro i hi
      rw [walk_getVert_eq_support w i (by rw [w.length_support, hw_len]; omega)]
      simp only [hw_sup, List.getElem_append_left hi]
    have hw_get_last : w.getVert (a :: t).length = (a :: t)[0]'(by omega) := by
      rw [walk_getVert_eq_support w (a :: t).length (by rw [w.length_support, hw_len]; omega)]
      simp only [hw_sup, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rfl
    have hw_edges_nodup : w.edges.Nodup := by
      rw [walk_edges_eq_finRange]
      refine List.Nodup.map ?_ (List.nodup_finRange w.length)
      intro i j hij
      have hi : i.val < (a :: t).length := hw_len ▸ i.isLt
      have hj : j.val < (a :: t).length := hw_len ▸ j.isLt
      have hget_next : ∀ k (hk : k < (a :: t).length),
          w.getVert (k + 1) = (a :: t)[(k + 1) % (a :: t).length]'(Nat.mod_lt _ (by omega)) := by
        intro k hk
        by_cases hk1 : k + 1 < (a :: t).length
        · rw [hw_get (k + 1) hk1]; congr 1; exact (Nat.mod_eq_of_lt hk1).symm
        · have hkeq : k + 1 = (a :: t).length := by omega
          rw [hkeq, hw_get_last]; congr 1; exact (Nat.mod_self _).symm
      dsimp only at hij
      rw [hw_get i.val hi, hw_get j.val hj, hget_next i.val hi, hget_next j.val hj, Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1)
      · exfalso
        have h1' := (List.Nodup.getElem_inj_iff hnodup).mp h1
        have h2' := (List.Nodup.getElem_inj_iff hnodup).mp h2
        by_cases hi1 : i.val + 1 < (a :: t).length <;> by_cases hj1 : j.val + 1 < (a :: t).length
        · rw [Nat.mod_eq_of_lt hj1] at h1'; rw [Nat.mod_eq_of_lt hi1] at h2'; omega
        · rw [show j.val + 1 = (a :: t).length by omega, Nat.mod_self] at h1'
          rw [Nat.mod_eq_of_lt hi1] at h2'; omega
        · rw [Nat.mod_eq_of_lt hj1] at h1'
          rw [show i.val + 1 = (a :: t).length by omega, Nat.mod_self] at h2'; omega
        · rw [show j.val + 1 = (a :: t).length by omega, Nat.mod_self] at h1'; omega
    exact ⟨a, w, ⟨⟨⟨hw_edges_nodup⟩, hw_ne⟩, hw_tail_nodup⟩, hw_len⟩

/-- Concatenate `k` nonempty, pairwise-disjoint `Nodup` vertex segments into a cycle of length
`∑ i, (seg i).length` whenever `3 ≤ ∑ i, (seg i).length`. -/
lemma exists_cycle_of_segments {k : ℕ} [NeZero k] (hk : 1 ≤ k) (seg : Fin k → List V)
    (hne : ∀ i : Fin k, seg i ≠ [])
    (hnodup : ∀ i : Fin k, (seg i).Nodup)
    (hdisj : ∀ i j : Fin k, i ≠ j → ∀ x, x ∈ seg i → x ∉ seg j)
    (hinner : ∀ i : Fin k, ∀ d (hd : d + 1 < (seg i).length), G.Adj (seg i)[d] (seg i)[d + 1])
    (hbridge : ∀ i : Fin k, G.Adj ((seg i).getLast (hne i)) ((seg (i + 1)).head (hne (i + 1))))
    (htot : 3 ≤ ∑ i : Fin k, (seg i).length) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = ∑ i : Fin k, (seg i).length := by
  let M := ∑ i : Fin k, (seg i).length
  have hM_pos : 0 < M := by omega
  have hlen_pos : ∀ i : Fin k, 0 < (seg i).length := fun i => List.length_pos_iff.mpr (hne i)
  let pref : ℕ → ℕ := fun m => ∑ i ∈ univ.filter (fun i : Fin k => i.val < m), (seg i).length
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_k : pref k = M := by
    have hfilt : univ.filter (fun i : Fin k => i.val < k) = univ := by ext i; simp
    simp only [pref, hfilt]; rfl
  have hpref_step : ∀ i : Fin k, pref (i.val + 1) = pref i.val + (seg i).length := by
    intro i
    have hsplit : univ.filter (fun j : Fin k => j.val < i.val + 1) =
        insert i (univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : i ∉ univ.filter (fun j : Fin k => j.val < i.val) := by simp
    dsimp only [pref]
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hpref_mono : ∀ a b : ℕ, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega
  have hpref_lt : ∀ (i : Fin k) (d : Fin (seg i).length), pref i.val + d.val < M := by
    intro i d
    have h1 := hpref_mono (i.val + 1) k i.isLt
    rw [hpref_step i, hpref_k] at h1
    have := d.isLt; omega
  let Φ_fn : (Σ i : Fin k, Fin (seg i).length) → Fin M :=
    fun p => ⟨pref p.1.val + p.2.val, hpref_lt p.1 p.2⟩
  have hΦ_inj : Function.Injective Φ_fn := by
    rintro ⟨i1, d1⟩ ⟨i2, d2⟩ heq
    have hv : pref i1.val + d1.val = pref i2.val + d2.val := congrArg Fin.val heq
    have hi : i1 = i2 := by
      by_contra hne'
      rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
      · have h1 := hpref_mono (i1.val + 1) i2.val hlt
        rw [hpref_step i1] at h1; have := d1.isLt; omega
      · have h1 := hpref_mono (i2.val + 1) i1.val hgt
        rw [hpref_step i2] at h1; have := d2.isLt; omega
    subst hi
    have hd : d1 = d2 := Fin.ext (by omega)
    rw [hd]
  have hΦ_bij : Function.Bijective Φ_fn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]; rfl
  let Φ : (Σ i : Fin k, Fin (seg i).length) ≃ Fin M := Equiv.ofBijective Φ_fn hΦ_bij
  let f : Fin M → V := fun t => let p := Φ.symm t; (seg p.1)[p.2.val]
  have hf_apply : ∀ (i : Fin k) (d : Fin (seg i).length), f (Φ ⟨i, d⟩) = (seg i)[d.val] :=
    fun i d => congrArg (fun p : Σ i : Fin k, Fin (seg i).length => (seg p.1)[p.2.val])
      (Equiv.symm_apply_apply Φ ⟨i, d⟩)
  let L : List V := List.ofFn f
  have hL_len : L.length = M := List.length_ofFn
  have hf_inj : Function.Injective f := by
    intro t1 t2 heq
    obtain ⟨⟨i1, d1⟩, rfl⟩ := Φ.surjective t1
    obtain ⟨⟨i2, d2⟩, rfl⟩ := Φ.surjective t2
    rw [hf_apply, hf_apply] at heq
    have hi : i1 = i2 := by
      by_contra hne'
      exact hdisj i1 i2 hne' _ (List.getElem_mem d1.isLt) (by rw [heq]; exact List.getElem_mem d2.isLt)
    subst hi
    have hd : d1 = d2 := Fin.ext ((List.Nodup.getElem_inj_iff (hnodup i1)).mp heq)
    rw [hd]
  have hL_nodup : L.Nodup := List.nodup_ofFn.mpr hf_inj
  have hL_adj : ∀ idx (hidx : idx < L.length),
      G.Adj L[idx] (L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro idx hidx
    have hidxM : idx < M := hL_len ▸ hidx
    simp only [L, List.getElem_ofFn, hL_len]
    obtain ⟨⟨i, d⟩, hid⟩ := Φ.surjective ⟨idx, hidxM⟩
    have hidx_eq : idx = pref i.val + d.val := by
      have := congrArg Fin.val hid
      simpa [Φ, Φ_fn] using this.symm
    have hf1 : f ⟨idx, hidxM⟩ = (seg i)[d.val] := by
      rw [← hid, hf_apply]
    rw [hf1]
    by_cases hdl : d.val + 1 < (seg i).length
    · have hnext : (⟨(idx + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = Φ ⟨i, ⟨d.val + 1, hdl⟩⟩ := by
        have hlt := hpref_lt i ⟨d.val + 1, hdl⟩
        ext; simp only [Φ, Φ_fn, Equiv.ofBijective_apply, hidx_eq]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnext, hf_apply]
      exact hinner i d.val hdl
    · have hdeq : d.val + 1 = (seg i).length := by have := d.isLt; omega
      have hnext : (⟨(idx + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) =
          Φ ⟨i + 1, ⟨0, hlen_pos (i + 1)⟩⟩ := by
        by_cases hil : i.val + 1 < k
        · have h1k : (1 : Fin k).val = 1 := by
            change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
          have hi1 : (i + 1).val = i.val + 1 := by
            simp [Fin.val_add, h1k, Nat.mod_eq_of_lt hil]
          have hsum : idx + 1 = pref (i.val + 1) := by rw [hidx_eq, hpref_step i]; omega
          have hlt : pref (i.val + 1) < M := by
            have := hpref_lt (i + 1) ⟨0, hlen_pos (i + 1)⟩; rw [hi1] at this; omega
          ext; simp only [Φ, Φ_fn, Equiv.ofBijective_apply, hi1, add_zero, hsum, Nat.mod_eq_of_lt hlt]
        · have hi_last : i.val = k - 1 := by have := i.isLt; omega
          have hi1 : (i + 1).val = 0 := by
            by_cases hk1 : k = 1
            · subst hk1; simp
            · have h1k : (1 : Fin k).val = 1 := by
                change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
              simp [Fin.val_add, h1k, hi_last, Nat.sub_add_cancel (by omega : 1 ≤ k)]
          have hsum : idx + 1 = M := by
            have h1 := hpref_step i
            have : i.val + 1 = k := by omega
            rw [this, hpref_k] at h1; omega
          ext; simp [Φ, Φ_fn, hi1, hpref_zero, hsum]
      rw [hnext, hf_apply]
      have hlast_eq : (seg i)[d.val] = (seg i).getLast (hne i) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead_eq : (seg (i + 1))[0]'(hlen_pos (i + 1)) = (seg (i + 1)).head (hne (i + 1)) :=
        (List.head_eq_getElem_zero (hne (i + 1))).symm
      rw [hlast_eq, hhead_eq]
      exact hbridge i
  obtain ⟨v, w, hwc, hwl⟩ := exists_cycle_of_list L (by omega) hL_nodup hL_adj
  exact ⟨v, w, hwc, hwl.trans hL_len⟩

end WalkHelpers

section MainLift

open ThomasonLollipop (cycEdge cycEdges)
open ThomassenStrongInd (auxGraph greenDeg)

/-- Step 6 of Thomassen (1997): lift a Hamiltonian cycle `cyc'` of the auxiliary graph having a
vertex `xStar ∈ I` of green degree 1 into a strictly longer cycle of `G`. -/
private lemma lift_aux_cycle_to_longer_cycle
    (V : Type) [Fintype V] (G : SimpleGraph V)
    (u : V) (c : G.Walk u u)
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn_eq : n = c.length)
    [DecidableEq {v : V // v ∈ c.support}]
    (cyc : Fin n ≃ {v : V // v ∈ c.support})
    (hcycEdge_adj : ∀ x y : {v : V // v ∈ c.support}, s(x, y) ∈ cycEdges cyc → G.Adj x.1 y.1)
    (out : {v : V // v ∈ c.support} → V)
    (hout_adj : ∀ v : {v : V // v ∈ c.support}, G.Adj v.1 (out v))
    (hout_not_c : ∀ v : {v : V // v ∈ c.support}, out v ∉ c.support)
    (I : Finset {v : V // v ∈ c.support})
    (r : {v : V // v ∈ c.support} → {v : V // v ∈ c.support})
    (hr_mem : ∀ v, v ∉ I → r v ∈ I)
    (hr_comp : ∀ v,
      (G.induce {x : V | x ∉ c.support}).connectedComponentMk ⟨out (r v), hout_not_c (r v)⟩ =
      (G.induce {x : V | x ∉ c.support}).connectedComponentMk ⟨out v, hout_not_c v⟩)
    (hI_inj_comp : ∀ x y, x ∈ I → y ∈ I →
      (G.induce {x : V | x ∉ c.support}).connectedComponentMk ⟨out x, hout_not_c x⟩ =
      (G.induce {x : V | x ∉ c.support}).connectedComponentMk ⟨out y, hout_not_c y⟩ → x = y)
    (cyc' : Fin n ≃ {v : V // v ∈ c.support})
    (hcyc'_adj : ∀ i : Fin n, (auxGraph cyc I r).Adj (cyc' i) (cyc' (i + 1)))
    (xStar : {v : V // v ∈ c.support}) (hxStar_I : xStar ∈ I)
    (hxStar_deg1 : greenDeg cyc cyc' xStar = 1) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ c.length + 1 ≤ w.length := by
  classical
  let W := {v : V // v ∈ c.support}
  let OutSet : Set V := {x : V | x ∉ c.support}
  let Gout : SimpleGraph OutSet := G.induce OutSet
  let outSub : W → OutSet := fun v => ⟨out v, hout_not_c v⟩
  let comp : W → Gout.ConnectedComponent := fun v => Gout.connectedComponentMk (outSub v)
  have hgreen_comp : ∀ x y : W, (auxGraph cyc I r).Adj x y → s(x, y) ∉ cycEdges cyc →
      x ∈ I → y ∉ I ∧ comp y = comp x := by
    intro x y hadj hnc hxI
    rcases hadj.2 with hc | ⟨hx', _⟩ | ⟨hy', hry⟩
    · exact absurd hc hnc
    · exact absurd hxI hx'
    · exact ⟨hy', by rw [← hry]; exact (hr_comp y).symm⟩
  let isGreenPrev (i : Fin n) : Prop := s(cyc' i, cyc' (i - 1)) ∉ cycEdges cyc
  let isGreenNext (i : Fin n) : Prop := s(cyc' i, cyc' (i + 1)) ∉ cycEdges cyc
  have hadj_prev : ∀ i : Fin n, (auxGraph cyc I r).Adj (cyc' i) (cyc' (i - 1)) := fun i => by
    have := hcyc'_adj (i - 1); simpa using this.symm
  have hadj_next : ∀ i : Fin n, (auxGraph cyc I r).Adj (cyc' i) (cyc' (i + 1)) := fun i =>
    hcyc'_adj i
  have hreach_prev : ∀ i : Fin n, cyc' i ∈ I → isGreenPrev i →
      Gout.Reachable (outSub (cyc' (i - 1))) (outSub (cyc' i)) := fun i hI hgp =>
    SimpleGraph.ConnectedComponent.eq.mp (hgreen_comp _ _ (hadj_prev i) hgp hI).2
  have hreach_next : ∀ i : Fin n, cyc' i ∈ I → isGreenNext i →
      Gout.Reachable (outSub (cyc' i)) (outSub (cyc' (i + 1))) := fun i hI hgn =>
    SimpleGraph.ConnectedComponent.eq.mp (hgreen_comp _ _ (hadj_next i) hgn hI).2.symm
  let seg : Fin n → List V := fun i =>
    if hI : cyc' i ∈ I then
      if hgp : isGreenPrev i then
        if hgn : isGreenNext i then
          let P := ((hreach_prev i hI hgp).trans (hreach_next i hI hgn)).some.toPath
          P.1.support.map Subtype.val
        else
          let P := (hreach_prev i hI hgp).some.toPath
          P.1.support.map Subtype.val ++ [(cyc' i).1]
      else
        if hgn : isGreenNext i then
          let P := (hreach_next i hI hgn).some.toPath
          (cyc' i).1 :: P.1.support.map Subtype.val
        else
          [(cyc' i).1]
    else
      [(cyc' i).1]
  have hseg_ne : ∀ i : Fin n, seg i ≠ [] := by
    intro i; dsimp only [seg]
    by_cases hI : cyc' i ∈ I
    · simp only [hI, ↓reduceDIte]
      by_cases hgp : isGreenPrev i
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte]
          exact mt List.map_eq_nil_iff.mp (SimpleGraph.Walk.support_ne_nil _)
        · simp only [hgn, ↓reduceDIte]
          exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i <;>
        · simp only [hgn, ↓reduceDIte]; exact List.cons_ne_nil _ _
    · simp only [hI, ↓reduceDIte]; exact List.cons_ne_nil _ _
  have hseg_nodup : ∀ i : Fin n, (seg i).Nodup := by
    intro i; dsimp only [seg]
    by_cases hI : cyc' i ∈ I
    · simp only [hI, ↓reduceDIte]
      by_cases hgp : isGreenPrev i
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte]
          exact List.Nodup.map Subtype.val_injective
            ((hreach_prev i hI hgp).trans (hreach_next i hI hgn)).some.toPath.2.support_nodup
        · simp only [hgn, ↓reduceDIte]
          rw [List.nodup_append]
          refine ⟨List.Nodup.map Subtype.val_injective (hreach_prev i hI hgp).some.toPath.2.support_nodup,
            List.nodup_singleton _, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
          intro heq; exact z.2 (heq ▸ (cyc' i).2)
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte]
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_,
            List.Nodup.map Subtype.val_injective (hreach_next i hI hgn).some.toPath.2.support_nodup⟩
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
          exact z.2 (hz ▸ (cyc' i).2)
        · simp only [hgn, ↓reduceDIte]; exact List.nodup_singleton _
    · simp only [hI, ↓reduceDIte]; exact List.nodup_singleton _
  have hseg_mem_prop : ∀ (i : Fin n) (x : V), x ∈ seg i →
      (x ∈ c.support → x = (cyc' i).1) ∧
      (∀ hx : x ∉ c.support, cyc' i ∈ I ∧ Gout.connectedComponentMk ⟨x, hx⟩ = comp (cyc' i)) := by
    intro i x hx
    dsimp only [seg] at hx
    by_cases hI : cyc' i ∈ I
    · simp only [hI, ↓reduceDIte] at hx
      by_cases hgp : isGreenPrev i
      · simp only [hgp, ↓reduceDIte] at hx
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte] at hx
          obtain ⟨z, hz_sup, rfl⟩ := List.mem_map.mp hx
          refine ⟨fun h => absurd h z.2, fun _ => ⟨hI, ?_⟩⟩
          have h1 := walk_support_comp _ z hz_sup
          exact h1.trans (SimpleGraph.ConnectedComponent.eq.mpr (hreach_prev i hI hgp))
        · simp only [hgn, ↓reduceDIte] at hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · obtain ⟨z, hz_sup, rfl⟩ := List.mem_map.mp hx
            refine ⟨fun h => absurd h z.2, fun _ => ⟨hI, ?_⟩⟩
            have h1 := walk_support_comp _ z hz_sup
            exact h1.trans (SimpleGraph.ConnectedComponent.eq.mpr (hreach_prev i hI hgp))
          · exact ⟨fun _ => rfl, fun h => absurd (cyc' i).2 h⟩
      · simp only [hgp, ↓reduceDIte] at hx
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte] at hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨fun _ => rfl, fun h => absurd (cyc' i).2 h⟩
          · obtain ⟨z, hz_sup, rfl⟩ := List.mem_map.mp hx
            refine ⟨fun h => absurd h z.2, fun _ => ⟨hI, ?_⟩⟩
            exact walk_support_comp _ z hz_sup
        · simp only [hgn, ↓reduceDIte, List.mem_singleton] at hx; subst hx
          exact ⟨fun _ => rfl, fun h => absurd (cyc' i).2 h⟩
    · simp only [hI, ↓reduceDIte, List.mem_singleton] at hx; subst hx
      exact ⟨fun _ => rfl, fun h => absurd (cyc' i).2 h⟩
  have hseg_disj : ∀ i j : Fin n, i ≠ j → ∀ x, x ∈ seg i → x ∉ seg j := by
    intro i j hij x hxi hxj
    by_cases hxc : x ∈ c.support
    · have h1 := (hseg_mem_prop i x hxi).1 hxc
      have h2 := (hseg_mem_prop j x hxj).1 hxc
      exact hij (cyc'.injective (Subtype.ext (h1.symm.trans h2)))
    · obtain ⟨hiI, hci⟩ := (hseg_mem_prop i x hxi).2 hxc
      obtain ⟨hjI, hcj⟩ := (hseg_mem_prop j x hxj).2 hxc
      exact hij (cyc'.injective (hI_inj_comp _ _ hiI hjI (hci.symm.trans hcj)))
  have hseg_inner : ∀ i : Fin n, ∀ d (hd : d + 1 < (seg i).length),
      G.Adj (seg i)[d] (seg i)[d + 1] := by
    intro i d
    dsimp only [seg]
    by_cases hI : cyc' i ∈ I
    · simp only [hI, ↓reduceDIte]
      by_cases hgp : isGreenPrev i
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte]
          intro hd
          simp only [List.length_map, List.getElem_map] at hd ⊢
          exact walk_support_adj _ d hd
        · simp only [hgn, ↓reduceDIte]
          intro hd
          set P := (hreach_prev i hI hgp).some.toPath
          have hlen_map : (P.1.support.map Subtype.val).length = P.1.support.length := List.length_map _
          simp only [List.length_append, List.length_map, List.length_singleton] at hd
          by_cases hd1 : d + 1 < P.1.support.length
          · have hdl1 : d < (P.1.support.map Subtype.val).length := by omega
            have hdl2 : d + 1 < (P.1.support.map Subtype.val).length := by omega
            rw [List.getElem_append_left hdl1, List.getElem_append_left hdl2,
              List.getElem_map, List.getElem_map]
            exact walk_support_adj P.1 d hd1
          · have hdeq : d = P.1.support.length - 1 := by omega
            have hd_lt : d < (P.1.support.map Subtype.val).length := by omega
            have hd1_ge : (P.1.support.map Subtype.val).length ≤ d + 1 := by omega
            rw [List.getElem_append_left hd_lt, List.getElem_append_right hd1_ge]
            have hne_map : P.1.support.map Subtype.val ≠ [] :=
              mt List.map_eq_nil_iff.mp P.1.support_ne_nil
            have hlast_eq : (P.1.support.map Subtype.val)[d]'hd_lt = out (cyc' i) := by
              have h1 : (P.1.support.map Subtype.val)[d]'hd_lt = (P.1.support.map Subtype.val).getLast hne_map := by
                rw [List.getLast_eq_getElem]; congr 1; omega
              rw [h1, List.getLast_map, walk_support_getLast]
            have hright_eq : ([(cyc' i).1])[d + 1 - (P.1.support.map Subtype.val).length]'(by rw [List.length_singleton, hlen_map]; omega) = (cyc' i).1 := by
              simp
            rw [hlast_eq, hright_eq]
            exact (hout_adj (cyc' i)).symm
      · simp only [hgp, ↓reduceDIte]
        by_cases hgn : isGreenNext i
        · simp only [hgn, ↓reduceDIte]
          intro hd
          set P := (hreach_next i hI hgn).some.toPath
          cases d with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            have h0 : P.1.support[0]'(List.length_pos_iff.mpr P.1.support_ne_nil) = outSub (cyc' i) := by
              rw [← List.head_eq_getElem_zero P.1.support_ne_nil, walk_support_head]
            rw [h0]
            exact hout_adj (cyc' i)
          | succ d' =>
            simp only [List.getElem_cons_succ, List.getElem_map]
            simp only [List.length_cons, List.length_map] at hd
            exact walk_support_adj P.1 d' (by omega)
        · simp only [hgn, ↓reduceDIte]
          intro hd; simp at hd
    · simp only [hI, ↓reduceDIte]
      intro hd; simp at hd
  have hseg_head : ∀ i : Fin n,
      (cyc' i ∈ I ∧ isGreenPrev i → (seg i).head (hseg_ne i) = out (cyc' (i - 1))) ∧
      (¬ (cyc' i ∈ I ∧ isGreenPrev i) → (seg i).head (hseg_ne i) = (cyc' i).1) := by
    intro i
    have hhead : ∀ h : seg i ≠ [],
        (cyc' i ∈ I ∧ isGreenPrev i → (seg i).head h = out (cyc' (i - 1))) ∧
        (¬ (cyc' i ∈ I ∧ isGreenPrev i) → (seg i).head h = (cyc' i).1) := by
      intro h
      dsimp only [seg] at h ⊢
      by_cases hI : cyc' i ∈ I
      · simp only [dif_pos hI] at h ⊢
        by_cases hgp : isGreenPrev i
        · simp only [dif_pos hgp] at h ⊢
          by_cases hgn : isGreenNext i
          · simp only [dif_pos hgn] at h ⊢
            refine ⟨fun _ => ?_, fun hnot => absurd ⟨hI, hgp⟩ hnot⟩
            rw [List.head_map, walk_support_head]
          · simp only [dif_neg hgn] at h ⊢
            refine ⟨fun _ => ?_, fun hnot => absurd ⟨hI, hgp⟩ hnot⟩
            rw [List.head_append_of_ne_nil (mt List.map_eq_nil_iff.mp (SimpleGraph.Walk.support_ne_nil _)),
              List.head_map, walk_support_head]
        · simp only [dif_neg hgp] at h ⊢
          by_cases hgn : isGreenNext i
          · simp only [dif_pos hgn] at h ⊢
            exact ⟨fun hc => absurd hc.2 hgp, fun _ => rfl⟩
          · simp only [dif_neg hgn] at h ⊢
            exact ⟨fun hc => absurd hc.2 hgp, fun _ => rfl⟩
      · simp only [dif_neg hI] at h ⊢
        exact ⟨fun hc => absurd hc.1 hI, fun _ => rfl⟩
    exact hhead (hseg_ne i)
  have hseg_last : ∀ i : Fin n,
      (cyc' i ∈ I ∧ isGreenNext i → (seg i).getLast (hseg_ne i) = out (cyc' (i + 1))) ∧
      (¬ (cyc' i ∈ I ∧ isGreenNext i) → (seg i).getLast (hseg_ne i) = (cyc' i).1) := by
    intro i
    have hlast : ∀ h : seg i ≠ [],
        (cyc' i ∈ I ∧ isGreenNext i → (seg i).getLast h = out (cyc' (i + 1))) ∧
        (¬ (cyc' i ∈ I ∧ isGreenNext i) → (seg i).getLast h = (cyc' i).1) := by
      intro h
      dsimp only [seg] at h ⊢
      by_cases hI : cyc' i ∈ I
      · simp only [dif_pos hI] at h ⊢
        by_cases hgp : isGreenPrev i
        · simp only [dif_pos hgp] at h ⊢
          by_cases hgn : isGreenNext i
          · simp only [dif_pos hgn] at h ⊢
            refine ⟨fun _ => ?_, fun hnot => absurd ⟨hI, hgn⟩ hnot⟩
            rw [List.getLast_map, walk_support_getLast]
          · simp only [dif_neg hgn] at h ⊢
            exact ⟨fun hc => absurd hc.2 hgn, fun _ => List.getLast_append_singleton _⟩
        · simp only [dif_neg hgp] at h ⊢
          by_cases hgn : isGreenNext i
          · simp only [dif_pos hgn] at h ⊢
            refine ⟨fun _ => ?_, fun hnot => absurd ⟨hI, hgn⟩ hnot⟩
            rw [List.getLast_cons (mt List.map_eq_nil_iff.mp (SimpleGraph.Walk.support_ne_nil _)),
              List.getLast_map, walk_support_getLast]
          · simp only [dif_neg hgn] at h ⊢
            exact ⟨fun hc => absurd hc.2 hgn, fun _ => rfl⟩
      · simp only [dif_neg hI] at h ⊢
        exact ⟨fun hc => absurd hc.1 hI, fun _ => rfl⟩
    exact hlast (hseg_ne i)
  have hseg_bridge : ∀ i : Fin n,
      G.Adj ((seg i).getLast (hseg_ne i)) ((seg (i + 1)).head (hseg_ne (i + 1))) := by
    intro i
    have hgp_next : isGreenPrev (i + 1) ↔ isGreenNext i := by
      simp only [isGreenPrev, isGreenNext, add_sub_cancel_right, Sym2.eq_swap]
    by_cases hgn : isGreenNext i
    · have hadj := hcyc'_adj i
      rcases hadj.2 with hc | ⟨hni, hr⟩ | ⟨hni1, hr⟩
      · exact absurd hc hgn
      · have hi1I : cyc' (i + 1) ∈ I := hr ▸ hr_mem (cyc' i) hni
        rw [(hseg_last i).2 (fun h => hni h.1),
            (hseg_head (i + 1)).1 ⟨hi1I, hgp_next.mpr hgn⟩, add_sub_cancel_right]
        exact hout_adj (cyc' i)
      · have hiI : cyc' i ∈ I := hr ▸ hr_mem (cyc' (i + 1)) hni1
        rw [(hseg_last i).1 ⟨hiI, hgn⟩, (hseg_head (i + 1)).2 (fun h => hni1 h.1)]
        exact (hout_adj (cyc' (i + 1))).symm
    · have hred : s(cyc' i, cyc' (i + 1)) ∈ cycEdges cyc := not_not.mp hgn
      rw [(hseg_last i).2 (fun h => hgn h.2),
          (hseg_head (i + 1)).2 (fun h => hgn (hgp_next.mp h.2))]
      exact hcycEdge_adj (cyc' i) (cyc' (i + 1)) hred
  have hlen_ge1 : ∀ i : Fin n, 1 ≤ (seg i).length := fun i => List.length_pos_iff.mpr (hseg_ne i)
  let iStar : Fin n := cyc'.symm xStar
  have hlen_star : 2 ≤ (seg iStar).length := by
    have hI : cyc' iStar ∈ I := by simpa [iStar] using hxStar_I
    have hdeg1 : greenDeg cyc cyc' (cyc' iStar) = 1 := by simpa [iStar] using hxStar_deg1
    unfold greenDeg at hdeg1
    simp only [Equiv.symm_apply_apply] at hdeg1
    have hxor : (isGreenPrev iStar ∧ ¬ isGreenNext iStar) ∨
        (¬ isGreenPrev iStar ∧ isGreenNext iStar) := by
      dsimp only [isGreenPrev, isGreenNext]
      by_cases h1 : s(cyc' iStar, cyc' (iStar - 1)) ∉ cycEdges cyc <;>
        by_cases h2 : s(cyc' iStar, cyc' (iStar + 1)) ∉ cycEdges cyc <;>
        simp [h1, h2] at hdeg1 ⊢
    dsimp only [seg]
    rw [dif_pos hI]
    rcases hxor with ⟨hgp, hgn⟩ | ⟨hgp, hgn⟩
    · rw [dif_pos hgp, dif_neg hgn]
      simp only [List.length_append, List.length_map, List.length_singleton]
      have := List.length_pos_iff.mpr (hreach_prev iStar hI hgp).some.toPath.1.support_ne_nil
      omega
    · rw [dif_neg hgp, dif_pos hgn]
      simp only [List.length_cons, List.length_map]
      have := List.length_pos_iff.mpr (hreach_next iStar hI hgn).some.toPath.1.support_ne_nil
      omega
  have htot_gt : n + 1 ≤ ∑ i : Fin n, (seg i).length := by
    rw [← add_sum_erase _ _ (mem_univ iStar)]
    have hrest : ∑ i ∈ univ.erase iStar, 1 ≤ ∑ i ∈ univ.erase iStar, (seg i).length :=
      Finset.sum_le_sum fun i _ => hlen_ge1 i
    simp only [Finset.sum_const, card_erase_of_mem (mem_univ iStar), card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrest
    omega
  obtain ⟨v, w, hwc, hwl⟩ := exists_cycle_of_segments (by omega) seg hseg_ne hseg_nodup
    hseg_disj hseg_inner hseg_bridge (by omega)
  exact ⟨v, w, hwc, by omega⟩

/-- **Thomassen (1997) Main Theorem** given Module 1 (Fleischner–Stiebitz) and
Module 3 (strong induction yielding a cycle with some vertex in `I` of green degree 1). -/
theorem chord_of_longest_cycle_cubic
    (hFS : ∀ {m : ℕ} [NeZero (3 * m)], 0 < m → ∀ (e : Fin m × Fin 3 ≃ Fin (3 * m)),
      ∃ col : Fin (3 * m) → Fin 3,
        (∀ i : Fin (3 * m), col i ≠ col (i + 1)) ∧
        (∀ j : Fin m, ∀ a b : Fin 3, a ≠ b → col (e (j, a)) ≠ col (e (j, b))))
    (hTh : ∀ {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} [NeZero n],
      3 ≤ n → ∀ (cyc : Fin n ≃ W) (I : Finset W), I.Nonempty →
      (∀ i : Fin n, ¬ (cyc i ∈ I ∧ cyc (i + 1) ∈ I)) →
      ∀ (r : W → W), (∀ v : W, v ∉ I → r v ∈ I) →
      (∀ v : W, v ∉ I → s(v, r v) ∉ cycEdges cyc) →
      ∃ cyc' : Fin n ≃ W,
        (∀ i : Fin n, (auxGraph cyc I r).Adj (cyc' i) (cyc' (i + 1))) ∧
        ∃ x ∈ I, greenDeg cyc cyc' x = 1)
    (V : Type) [Fintype V] (G : SimpleGraph V)
    (hconn : 3 < Fintype.card V ∧ ∀ S : Finset V, S.card < 3 → (G.induce (↑S : Set V)ᶜ).Connected)
    (hcubic : ∀ v : V, (G.neighborSet v).ncard = 3)
    (u : V) (c : G.Walk u u)
    (hcyc : c.IsCycle)
    (hlong : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) :
    ∃ x y, G.Adj x y ∧ x ∈ c.support ∧ y ∈ c.support ∧ s(x, y) ∉ c.edges := by
  classical
  by_contra hnochord
  push Not at hnochord
  -- Step 1: Extract cyclic bijection cyc : Fin n ≃ W on W = {v : V // v ∈ c.support}
  let n := c.length
  have hn3 : 3 ≤ n := hcyc.three_le_length
  have : NeZero n := ⟨by omega⟩
  have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  let W := {v : V // v ∈ c.support}
  have : Fintype W := Fintype.ofFinite W
  let cycFn : Fin n → W := fun i => ⟨c.getVert i.val, c.getVert_mem_support i.val⟩
  have hcyc_get_last : c.getVert n = c.getVert 0 := by
    rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have hcycFn_inj : Function.Injective cycFn := by
    intro i j hij
    have hveq : c.getVert i.val = c.getVert j.val := congrArg Subtype.val hij
    let i' : ℕ := if i.val = 0 then n else i.val
    let j' : ℕ := if j.val = 0 then n else j.val
    have hi'_eq : c.getVert i' = c.getVert i.val := by
      dsimp [i']; split_ifs with h
      · rw [h, hcyc_get_last]
      · rfl
    have hj'_eq : c.getVert j' = c.getVert j.val := by
      dsimp [j']; split_ifs with h
      · rw [h, hcyc_get_last]
      · rfl
    have hsup_len : c.support.length = n + 1 := c.length_support
    have htail_len : c.support.tail.length = n := by
      rw [List.length_tail, hsup_len]; omega
    have hget_tail : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ n),
        c.support.tail[m - 1]'(by omega) = c.getVert m := by
      intro m hm1 hm2
      rw [List.getElem_tail, ← walk_getVert_eq_support c (m - 1 + 1) (by omega)]
      congr 1; omega
    have hi'1 : 1 ≤ i' := by dsimp [i']; split_ifs <;> omega
    have hi'2 : i' ≤ n := by dsimp [i']; split_ifs <;> [exact le_rfl; exact Nat.le_of_lt i.isLt]
    have hj'1 : 1 ≤ j' := by dsimp [j']; split_ifs <;> omega
    have hj'2 : j' ≤ n := by dsimp [j']; split_ifs <;> [exact le_rfl; exact Nat.le_of_lt j.isLt]
    have hteq : c.support.tail[i' - 1]'(by omega) = c.support.tail[j' - 1]'(by omega) := by
      rw [hget_tail i' hi'1 hi'2, hget_tail j' hj'1 hj'2, hi'_eq, hj'_eq, hveq]
    have hidx_eq : i' - 1 = j' - 1 :=
      (List.Nodup.getElem_inj_iff hcyc.support_nodup).mp hteq
    have hije : i' = j' := by omega
    dsimp [i', j'] at hije
    have hi_lt := i.isLt; have hj_lt := j.isLt
    split_ifs at hije with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · omega
    · omega
    · exact Fin.ext hije
  have hcycFn_surj : Function.Surjective cycFn := by
    rintro ⟨v, hv⟩
    obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hk : k < n
    · exact ⟨⟨k, hk⟩, Subtype.ext hk_eq⟩
    · have hkn : k = n := by omega
      exact ⟨⟨0, by omega⟩, Subtype.ext (by change c.getVert 0 = v; rw [← hcyc_get_last, ← hkn, hk_eq])⟩
  let cyc : Fin n ≃ W := Equiv.ofBijective cycFn ⟨hcycFn_inj, hcycFn_surj⟩
  have hcyc_adj : ∀ i : Fin n, G.Adj (cyc i).1 (cyc (i + 1)).1 := by
    intro i
    change G.Adj (c.getVert i.val) (c.getVert (i + 1).val)
    by_cases hi : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      rw [hval]
      exact c.adj_getVert_succ i.isLt
    · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
      have hval : (i + 1).val = 0 := by
        simp [Fin.val_add, hi_eq, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h0 : c.getVert 0 = c.getVert (i.val + 1) := by
        rw [← hcyc_get_last]; congr 1; omega
      rw [hval, h0]
      exact c.adj_getVert_succ i.isLt
  have hcyc_edges_iff : ∀ x y : W, s(x.1, y.1) ∈ c.edges ↔ s(x, y) ∈ cycEdges cyc := by
    intro x y
    rw [walk_mem_edges_iff_exists_getVert]
    simp only [cycEdges, mem_image, mem_univ, true_and, cycEdge]
    constructor
    · rintro ⟨k, hk, he⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      have hget1 : (cyc ⟨k, hk⟩).1 = c.getVert k := rfl
      have hget2 : (cyc (⟨k, hk⟩ + 1)).1 = c.getVert (k + 1) := by
        change c.getVert ((⟨k, hk⟩ : Fin n) + 1).val = c.getVert (k + 1)
        by_cases hk1 : k + 1 < n
        · rw [show ((⟨k, hk⟩ : Fin n) + 1).val = k + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hk1]]
        · have hke : k + 1 = n := by omega
          rw [show ((⟨k, hk⟩ : Fin n) + 1).val = 0 by
            simp [Fin.val_add, show k = n - 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
          rw [hke, hcyc_get_last]
      rw [Sym2.eq_iff] at he ⊢
      rw [← hget1, ← hget2] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
      · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
    · rintro ⟨i, hi⟩
      refine ⟨i.val, i.isLt, ?_⟩
      have hget1 : (cyc i).1 = c.getVert i.val := rfl
      have hget2 : (cyc (i + 1)).1 = c.getVert (i.val + 1) := by
        change c.getVert (i + 1).val = c.getVert (i.val + 1)
        by_cases hi1 : i.val + 1 < n
        · rw [show (i + 1).val = i.val + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hi1]]
        · have hie : i.val + 1 = n := by have := i.isLt; omega
          rw [show (i + 1).val = 0 by
            simp [Fin.val_add, show i.val = n - 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
          rw [hie, hcyc_get_last]
      rw [Sym2.eq_iff] at hi ⊢
      rw [← hget1, ← hget2]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Subtype.val h1.symm, congrArg Subtype.val h2.symm⟩
      · exact Or.inr ⟨congrArg Subtype.val h2.symm, congrArg Subtype.val h1.symm⟩
  -- Helper: s(x, y) ∈ cycEdges cyc → G.Adj x.1 y.1
  have hcycEdge_adj : ∀ x y : W, s(x, y) ∈ cycEdges cyc → G.Adj x.1 y.1 := by
    intro x y hmem
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    rw [cycEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcyc_adj i
    · exact (hcyc_adj i).symm
  -- Step 2: Every vertex v : W has a unique neighbor out v ∉ c.support!
  have hdeg3 : ∀ v : V, (G.neighborFinset v).card = 3 := by
    intro v
    have h := hcubic v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at h
    exact h
  have hout_ex : ∀ v : W, ∃! y : V, G.Adj v.1 y ∧ y ∉ c.support := by
    intro v
    let a := (cyc (cyc.symm v - 1)).1
    let b := (cyc (cyc.symm v + 1)).1
    have ha_adj : G.Adj v.1 a := by
      have := hcyc_adj (cyc.symm v - 1)
      simpa [a] using this.symm
    have hb_adj : G.Adj v.1 b := by
      have := hcyc_adj (cyc.symm v)
      simpa [b] using this
    have hab_ne : a ≠ b := by
      intro h
      have h1 := cyc.injective (Subtype.ext h)
      have hstep : (cyc.symm v + 1) + 1 = cyc.symm v := by
        have := congrArg (fun x => x + 1) h1
        rw [sub_add_cancel] at this; exact this.symm
      have hmod := congrArg Fin.val hstep
      simp only [Fin.val_add, h1n, Nat.mod_add_mod] at hmod
      have hilt := (cyc.symm v).isLt
      by_cases hlt : (cyc.symm v).val + 1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have ha_mem : a ∈ G.neighborFinset v.1 := (SimpleGraph.mem_neighborFinset G _ _).mpr ha_adj
    have hb_mem : b ∈ (G.neighborFinset v.1).erase a :=
      mem_erase.mpr ⟨hab_ne.symm, (SimpleGraph.mem_neighborFinset G _ _).mpr hb_adj⟩
    let rem := ((G.neighborFinset v.1).erase a).erase b
    have hrem_card : rem.card = 1 := by
      have h1 := card_erase_add_one ha_mem
      have h2 := card_erase_add_one hb_mem
      have h3 := hdeg3 v.1
      dsimp only [rem]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hy_mem : y ∈ rem := by rw [hy_eq]; exact mem_singleton_self y
    have hy_neb : y ≠ b := (mem_erase.mp hy_mem).1
    have hy_nea : y ≠ a := (mem_erase.mp (mem_erase.mp hy_mem).2).1
    have hy_adj : G.Adj v.1 y :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (mem_erase.mp (mem_erase.mp hy_mem).2).2
    have hno_other_in_c : ∀ z : V, G.Adj v.1 z → z ∈ c.support → z = a ∨ z = b := by
      intro z hz_adj hz_sup
      have hce : s(v.1, z) ∈ c.edges := hnochord v.1 z hz_adj v.2 hz_sup
      have hce' : s(v, ⟨z, hz_sup⟩) ∈ cycEdges cyc := (hcyc_edges_iff v ⟨z, hz_sup⟩).mp hce
      obtain ⟨i, _, hi⟩ := mem_image.mp hce'
      rw [cycEdge, Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        have hi_eq : i = cyc.symm v := by rw [← h1, Equiv.symm_apply_apply]
        have := congrArg Subtype.val h2
        dsimp at this; rw [← this, hi_eq]
      · left
        have hi_eq : i + 1 = cyc.symm v := by rw [← h2, Equiv.symm_apply_apply]
        have hi' : i = cyc.symm v - 1 := by rw [← hi_eq, add_sub_cancel_right]
        have := congrArg Subtype.val h1
        dsimp at this; rw [← this, hi']
    have hy_not_c : y ∉ c.support := fun hyc => by
      rcases hno_other_in_c y hy_adj hyc with rfl | rfl
      · exact hy_nea rfl
      · exact hy_neb rfl
    refine ⟨y, ⟨hy_adj, hy_not_c⟩, fun z ⟨hz_adj, hz_not_c⟩ => ?_⟩
    have hz_nea : z ≠ a := fun h => hz_not_c (h ▸ (cyc (cyc.symm v - 1)).2)
    have hz_neb : z ≠ b := fun h => hz_not_c (h ▸ (cyc (cyc.symm v + 1)).2)
    have hz_rem : z ∈ rem := mem_erase.mpr ⟨hz_neb, mem_erase.mpr ⟨hz_nea,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hz_adj⟩⟩
    rw [hy_eq, mem_singleton] at hz_rem
    exact hz_rem
  let out : W → V := fun v => (hout_ex v).choose
  have hout_adj : ∀ v : W, G.Adj v.1 (out v) := fun v => (hout_ex v).choose_spec.1.1
  have hout_not_c : ∀ v : W, out v ∉ c.support := fun v => (hout_ex v).choose_spec.1.2
  have hout_uniq : ∀ (v : W) (z : V), G.Adj v.1 z → z ∉ c.support → z = out v :=
    fun v z h1 h2 => (hout_ex v).choose_spec.2 z ⟨h1, h2⟩
  -- Step 3: Connected components of Gout = G[(c.support)ᶜ]
  let OutSet : Set V := {x : V | x ∉ c.support}
  let Gout : SimpleGraph OutSet := G.induce OutSet
  let outSub : W → OutSet := fun v => ⟨out v, hout_not_c v⟩
  let comp : W → Gout.ConnectedComponent := fun v => Gout.connectedComponentMk (outSub v)
  -- For every component j in image of comp, |A_j| ≥ 3 (by 3-connectivity of G!)
  let A (j : Gout.ConnectedComponent) : Finset W := univ.filter (fun v : W => comp v = j)
  have hA_ge3 : ∀ v0 : W, 3 ≤ (A (comp v0)).card := by
    intro v0
    by_contra hlt
    let S : Finset V := (A (comp v0)).image Subtype.val
    have hScard : S.card < 3 := by
      have : S.card ≤ (A (comp v0)).card := Finset.card_image_le
      omega
    have hGS_conn : (G.induce (↑S : Set V)ᶜ).Connected := hconn.2 S hScard
    -- out v0 ∉ S, and there exists w0 : W with w0.1 ∉ S (since |W| = n ≥ 3 > S.card)
    have hout_notS : out v0 ∈ (↑S : Set V)ᶜ := by
      intro hmem
      obtain ⟨x, _, hx⟩ := mem_image.mp (Finset.mem_coe.mp hmem)
      exact hout_not_c v0 (hx ▸ x.2)
    have hex_w0 : ∃ w0 : W, w0.1 ∈ (↑S : Set V)ᶜ := by
      have hcardW : Fintype.card W = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr cyc.symm
      have hcard_lt : (A (comp v0)).card < (univ : Finset W).card := by
        rw [card_univ, hcardW]; omega
      have hex_not : ∃ w0 : W, w0 ∉ A (comp v0) := by
        by_contra hall
        push Not at hall
        have hsub : (univ : Finset W) ⊆ A (comp v0) := fun w _ => hall w
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨w0, hw0_not⟩ := hex_not
      refine ⟨w0, fun hmem => hw0_not ?_⟩
      obtain ⟨x, hxA, hx_eq⟩ := mem_image.mp (Finset.mem_coe.mp hmem)
      have : x = w0 := Subtype.ext hx_eq
      rwa [← this]
    obtain ⟨w0, hw0_notS⟩ := hex_w0
    obtain ⟨p⟩ := hGS_conn ⟨out v0, hout_notS⟩ ⟨w0.1, hw0_notS⟩
    -- Find first index t ≤ p.length where (p.getVert t).1 ∈ c.support
    have hex_hit : ∃ t : ℕ, t ≤ p.length ∧ (p.getVert t).1 ∈ c.support :=
      ⟨p.length, le_rfl, by rw [SimpleGraph.Walk.getVert_length]; exact w0.2⟩
    let t := Nat.find hex_hit
    have ht_spec : t ≤ p.length ∧ (p.getVert t).1 ∈ c.support := Nat.find_spec hex_hit
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      have := ht_spec.2
      rw [ht0, SimpleGraph.Walk.getVert_zero] at this
      exact hout_not_c v0 this
    have hbefore : ∀ m < t, (p.getVert m).1 ∉ c.support := fun m hm hmem =>
      Nat.find_min hex_hit hm ⟨by omega, hmem⟩
    -- Build walk in Gout from outSub v0 to ⟨(p.getVert (t - 1)).1, _⟩ by induction on m < t
    have hreach : ∀ m (hm : m < t),
        Gout.connectedComponentMk ⟨(p.getVert m).1, hbefore m hm⟩ = comp v0 := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : (⟨(p.getVert 0).1, hbefore 0 ht_pos⟩ : OutSet) = outSub v0 :=
          Subtype.ext (congrArg (Subtype.val : {x // x ∈ (↑S : Set V)ᶜ} → V) p.getVert_zero)
        rw [h0]
      | succ m ihm =>
        intro hm
        have hadj_G : G.Adj (p.getVert m).1 (p.getVert (m + 1)).1 :=
          p.adj_getVert_succ (by omega)
        have hadj_out : Gout.Adj ⟨(p.getVert m).1, hbefore m (by omega)⟩
            ⟨(p.getVert (m + 1)).1, hbefore (m + 1) hm⟩ := hadj_G
        have heq_c : Gout.connectedComponentMk ⟨(p.getVert (m + 1)).1, hbefore (m + 1) hm⟩ =
            Gout.connectedComponentMk ⟨(p.getVert m).1, hbefore m (by omega)⟩ :=
          (SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj_out .nil⟩).symm
        exact heq_c.trans (ihm (by omega))
    -- Now vertex x = ⟨(p.getVert t).1, ht_spec.2⟩ : W is adjacent to (p.getVert (t-1)).1 ∉ c.support!
    let x : W := ⟨(p.getVert t).1, ht_spec.2⟩
    have hadj_xt : G.Adj x.1 (p.getVert (t - 1)).1 := by
      have hstep := p.adj_getVert_succ (i := t - 1) (by omega)
      have hgt : p.getVert (t - 1 + 1) = p.getVert t := by congr 1; omega
      rw [hgt] at hstep
      exact hstep.symm
    have hout_x : (p.getVert (t - 1)).1 = out x :=
      hout_uniq x (p.getVert (t - 1)).1 hadj_xt (hbefore (t - 1) (by omega))
    have hcomp_x : comp x = comp v0 := by
      have h1 := hreach (t - 1) (by omega)
      have h2 : (⟨(p.getVert (t - 1)).1, hbefore (t - 1) (by omega)⟩ : OutSet) = outSub x :=
        Subtype.ext hout_x
      rw [h2] at h1
      exact h1
    have hx_in_S : x.1 ∈ S := mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hcomp_x⟩, rfl⟩
    exact (p.getVert t).2 (Finset.mem_coe.mpr hx_in_S)
  -- No two consecutive vertices of C have the same component (by IsLongestCycle c!)
  have hcomp_nonconsec : ∀ i : Fin n, comp (cyc i) ≠ comp (cyc (i + 1)) := by
    intro i heq
    have hreach : Gout.Reachable (outSub (cyc i)) (outSub (cyc (i + 1))) :=
      SimpleGraph.ConnectedComponent.eq.mp heq
    let P := hreach.some.toPath
    let seg0 : List V := List.ofFn (fun k : Fin n => (cyc (i + 1 + k)).1)
    let seg1 : List V := P.1.support.map Subtype.val
    let seg : Fin 2 → List V := fun b => if b = 0 then seg0 else seg1
    have hseg0_len : seg0.length = n := List.length_ofFn
    have hseg1_ne : seg1 ≠ [] := mt List.map_eq_nil_iff.mp P.1.support_ne_nil
    have hseg0_ne : seg0 ≠ [] := by intro h; rw [h] at hseg0_len; simp at hseg0_len; omega
    have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by
      fin_cases b
      · left; rfl
      · right; rfl
    have hseg_ne : ∀ b : Fin 2, seg b ≠ [] := by
      intro b
      rcases hfin2 b with rfl | rfl
      · simpa [seg] using hseg0_ne
      · simpa [seg] using hseg1_ne
    have hseg0_nodup : seg0.Nodup := by
      refine List.nodup_ofFn.mpr fun a b hab => ?_
      exact add_left_cancel (cyc.injective (Subtype.ext hab))
    have hseg1_nodup : seg1.Nodup :=
      List.Nodup.map Subtype.val_injective P.2.support_nodup
    have hseg_nodup : ∀ b : Fin 2, (seg b).Nodup := by
      intro b
      rcases hfin2 b with rfl | rfl
      · simpa [seg] using hseg0_nodup
      · simpa [seg] using hseg1_nodup
    have hseg_disj : ∀ a b : Fin 2, a ≠ b → ∀ x, x ∈ seg a → x ∉ seg b := by
      have h01 : ∀ x, x ∈ seg0 → x ∉ seg1 := by
        intro x hx0 hx1
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx0
        obtain ⟨z, _, hz⟩ := List.mem_map.mp hx1
        exact z.2 (hz ▸ (cyc (i + 1 + k)).2)
      intro a b hab x hxa hxb
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · exact hab rfl
      · exact h01 x hxa hxb
      · exact h01 x hxb hxa
      · exact hab rfl
    have hseg_inner : ∀ b : Fin 2, ∀ d (hd : d + 1 < (seg b).length),
        G.Adj (seg b)[d] (seg b)[d + 1] := by
      intro b
      rcases hfin2 b with rfl | rfl
      · intro d hd
        simp only [seg, ↓reduceIte, seg0, List.getElem_ofFn, hseg0_len] at hd ⊢
        have hstep : (⟨d, by omega⟩ : Fin n) + 1 = ⟨d + 1, hd⟩ := by
          ext; simp [Fin.val_add, h1n, Nat.mod_eq_of_lt hd]
        rw [← hstep, ← add_assoc]
        exact hcyc_adj (i + 1 + ⟨d, by omega⟩)
      · intro d hd
        simp only [seg, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, seg1,
          List.length_map, List.getElem_map] at hd ⊢
        exact walk_support_adj P.1 d hd
    have hseg_bridge : ∀ b : Fin 2,
        G.Adj ((seg b).getLast (hseg_ne b)) ((seg (b + 1)).head (hseg_ne (b + 1))) := by
      intro b
      rcases hfin2 b with rfl | rfl
      · -- seg 0 last = cyc i, seg 1 head = out (cyc i)
        have h0 : (seg 0).getLast (hseg_ne 0) = (cyc i).1 := by
          rw [List.getLast_eq_getElem]
          simp only [seg, ↓reduceIte, seg0, List.length_ofFn, List.getElem_ofFn]
          have hnm1 : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
            ext; rw [Fin.val_neg', h1n, Nat.mod_eq_of_lt (by omega)]
          rw [hnm1, add_neg_cancel_right]
        have h1 : (seg (0 + 1)).head (hseg_ne (0 + 1)) = out (cyc i) := by
          have : (0 : Fin 2) + 1 = 1 := rfl
          simp only [this, seg, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, seg1]
          rw [List.head_map, walk_support_head]
        rw [h0, h1]
        exact hout_adj (cyc i)
      · -- seg 1 last = out (cyc (i + 1)), seg 0 head = cyc (i + 1)
        have h0 : (seg 1).getLast (hseg_ne 1) = out (cyc (i + 1)) := by
          simp only [seg, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, seg1]
          rw [List.getLast_map, walk_support_getLast]
        have h1 : (seg (1 + 1)).head (hseg_ne (1 + 1)) = (cyc (i + 1)).1 := by
          have : (1 : Fin 2) + 1 = 0 := rfl
          simp only [this, seg, ↓reduceIte, seg0]
          rw [List.head_eq_getElem_zero]
          simp
        rw [h0, h1]
        exact (hout_adj (cyc (i + 1))).symm
    have htot : n + 1 ≤ ∑ b : Fin 2, (seg b).length := by
      rw [Fin.sum_univ_two]
      have h1 : 1 ≤ seg1.length := List.length_pos_iff.mpr hseg1_ne
      simp only [seg, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hseg0_len]
      omega
    obtain ⟨v, w, hwc, hwl⟩ := exists_cycle_of_segments (by omega) seg hseg_ne hseg_nodup
      hseg_disj hseg_inner hseg_bridge (by omega)
    have hle := hlong v w hwc
    omega
  -- Step 4: Pick 3 vertices per component, apply Module 1 (Fleischner-Stiebitz) to get I!
  let Comps : Finset Gout.ConnectedComponent := univ.image comp
  have hComps_ne : Comps.Nonempty := ⟨comp (cyc 0), mem_image_of_mem _ (mem_univ _)⟩
  let m := Comps.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hComps_ne
  have : NeZero (3 * m) := ⟨by omega⟩
  have h1_3m : (1 : Fin (3 * m)).val = 1 := by change 1 % (3 * m) = 1; exact Nat.mod_eq_of_lt (by omega)
  let compEquiv : Fin m ≃ {j : Gout.ConnectedComponent // j ∈ Comps} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Comps)).symm
  have hpick_ex : ∀ j : Fin m, ∃ f : Fin 3 ↪ W, ∀ a : Fin 3, f a ∈ A (compEquiv j).1 := by
    intro j
    obtain ⟨v0, _, hv0⟩ := mem_image.mp (compEquiv j).2
    have hge3 : 3 ≤ (A (compEquiv j).1).card := by rw [← hv0]; exact hA_ge3 v0
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    let eT : Fin 3 ≃ {w : W // w ∈ T} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    refine ⟨⟨fun a => (eT a).1, fun a b h => eT.injective (Subtype.ext h)⟩, fun a => hTsub (eT a).2⟩
  choose pick hpick_mem using hpick_ex
  have hpick_comp : ∀ j (a : Fin 3), comp (pick j a) = (compEquiv j).1 := fun j a =>
    (mem_filter.mp (hpick_mem j a)).2
  have hpick_inj : Function.Injective (fun p : Fin m × Fin 3 => cyc.symm (pick p.1 p.2)) := by
    rintro ⟨j1, a1⟩ ⟨j2, a2⟩ heq
    have hw : pick j1 a1 = pick j2 a2 := cyc.symm.injective heq
    have hc : (compEquiv j1).1 = (compEquiv j2).1 := by
      rw [← hpick_comp j1 a1, ← hpick_comp j2 a2, hw]
    have hj : j1 = j2 := compEquiv.injective (Subtype.ext hc)
    subst hj
    have ha : a1 = a2 := (pick j1).injective hw
    exact Prod.ext rfl ha
  let Upos : Finset (Fin n) := univ.image (fun p : Fin m × Fin 3 => cyc.symm (pick p.1 p.2))
  have hUpos_card : Upos.card = 3 * m := by
    rw [Finset.card_image_of_injective _ hpick_inj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  let uEmb : Fin (3 * m) ↪o Fin n := Upos.orderEmbOfFin hUpos_card
  have hU_mem : ∀ p : Fin m × Fin 3, ∃ idx : Fin (3 * m), uEmb idx = cyc.symm (pick p.1 p.2) := by
    intro p
    have hm' : cyc.symm (pick p.1 p.2) ∈ (Upos : Set (Fin n)) :=
      mem_image_of_mem _ (mem_univ p)
    rw [← Finset.range_orderEmbOfFin Upos hUpos_card] at hm'
    exact Set.mem_range.mp hm'
  let eFn : Fin m × Fin 3 → Fin (3 * m) := fun p => (hU_mem p).choose
  have heFn_spec : ∀ p : Fin m × Fin 3, uEmb (eFn p) = cyc.symm (pick p.1 p.2) :=
    fun p => (hU_mem p).choose_spec
  have heFn_inj : Function.Injective eFn := by
    intro p1 p2 heq
    have := congrArg uEmb heq
    rw [heFn_spec p1, heFn_spec p2] at this
    exact hpick_inj this
  have heFn_bij : Function.Bijective eFn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨heFn_inj, ?_⟩
    simp [mul_comm]
  let e : Fin m × Fin 3 ≃ Fin (3 * m) := Equiv.ofBijective eFn heFn_bij
  obtain ⟨col, hcol_cyc, hcol_tri⟩ := hFS hm_pos e
  let I : Finset W := (univ.filter (fun x : Fin (3 * m) => col x = 0)).image (fun x => cyc (uEmb x))
  -- Every component j : Fin m has a UNIQUE representative in I!
  have hI_mem_iff : ∀ w : W, w ∈ I ↔ ∃ x : Fin (3 * m), col x = 0 ∧ cyc (uEmb x) = w := by
    intro w; simp [I]
  have hI_unique_comp : ∀ j : Fin m, ∃! w : W, w ∈ I ∧ comp w = (compEquiv j).1 := by
    intro j
    have htri_bij : Function.Bijective (fun a : Fin 3 => col (e (j, a))) :=
      (Finite.injective_iff_bijective).mp fun a b hab => by
        by_contra hne; exact hcol_tri j a b hne hab
    obtain ⟨a0, ha0⟩ := htri_bij.surjective 0
    let w0 := pick j a0
    have hw0_eq : cyc (uEmb (e (j, a0))) = w0 := by
      change cyc (uEmb (eFn (j, a0))) = w0
      rw [heFn_spec, Equiv.apply_symm_apply]
    have hw0_I : w0 ∈ I := (hI_mem_iff w0).mpr ⟨e (j, a0), ha0, hw0_eq⟩
    refine ⟨w0, ⟨hw0_I, hpick_comp j a0⟩, fun w ⟨hwI, hwcomp⟩ => ?_⟩
    obtain ⟨x, hx0, rfl⟩ := (hI_mem_iff w).mp hwI
    obtain ⟨⟨j', a'⟩, rfl⟩ := e.surjective x
    have hw'_eq : cyc (uEmb (e (j', a'))) = pick j' a' := by
      change cyc (uEmb (eFn (j', a'))) = pick j' a'
      rw [heFn_spec, Equiv.apply_symm_apply]
    rw [hw'_eq] at hwcomp ⊢
    have hj' : j' = j := compEquiv.injective (Subtype.ext ((hpick_comp j' a').symm.trans hwcomp))
    subst hj'
    have ha' : a' = a0 := htri_bij.injective (hx0.trans ha0.symm)
    rw [ha']
  have hI_ne : I.Nonempty := by
    obtain ⟨w, hw, _⟩ := hI_unique_comp ⟨0, hm_pos⟩
    exact ⟨w, hw.1⟩
  have hI_indep : ∀ i : Fin n, ¬ (cyc i ∈ I ∧ cyc (i + 1) ∈ I) := by
    intro i ⟨h1, h2⟩
    obtain ⟨x1, hx1_0, hx1_eq⟩ := (hI_mem_iff _).mp h1
    obtain ⟨x2, hx2_0, hx2_eq⟩ := (hI_mem_iff _).mp h2
    have hu1 : uEmb x1 = i := cyc.injective hx1_eq
    have hu2 : uEmb x2 = i + 1 := cyc.injective hx2_eq
    have hx_step : x2 = x1 + 1 := by
      by_cases hi1 : i.val + 1 < n
      · have hval2 : (uEmb x2).val = (uEmb x1).val + 1 := by
          rw [hu1, hu2, Fin.val_add, h1n, Nat.mod_eq_of_lt hi1]
        have hx_lt : x1 < x2 := by
          by_contra hle; push Not at hle
          have : (uEmb x2).val ≤ (uEmb x1).val := uEmb.monotone hle
          omega
        have hx_lt_val : x1.val < x2.val := hx_lt
        have hx_next : x2.val = x1.val + 1 := by
          by_contra hne
          have hmid_lt : x1.val + 1 < 3 * m := by have := x2.isLt; omega
          let ym : Fin (3 * m) := ⟨x1.val + 1, hmid_lt⟩
          have h1' : (uEmb x1).val < (uEmb ym).val := uEmb.strictMono (by change x1.val < x1.val + 1; omega)
          have h2' : (uEmb ym).val < (uEmb x2).val := uEmb.strictMono (by change x1.val + 1 < x2.val; omega)
          omega
        ext; simp [Fin.val_add, h1_3m, Nat.mod_eq_of_lt (by have := x2.isLt; omega : x1.val + 1 < 3 * m), hx_next]
      · have hi_last : i.val = n - 1 := by have := i.isLt; omega
        have hu1_val : (uEmb x1).val = n - 1 := by rw [hu1, hi_last]
        have hu2_val : (uEmb x2).val = 0 := by
          rw [hu2, Fin.val_add, h1n, hi_last, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        have hx1_last : x1.val = 3 * m - 1 := by
          by_contra hne
          have hlt : x1.val + 1 < 3 * m := by have := x1.isLt; omega
          have hgt : (uEmb x1).val < (uEmb ⟨x1.val + 1, hlt⟩).val :=
            uEmb.strictMono (by change x1.val < x1.val + 1; omega)
          have := (uEmb ⟨x1.val + 1, hlt⟩).isLt; omega
        have hx2_zero : x2.val = 0 := by
          by_contra hne
          have hgt : (uEmb ⟨0, by omega⟩).val < (uEmb x2).val :=
            uEmb.strictMono (by change 0 < x2.val; omega)
          omega
        ext; simp [Fin.val_add, h1_3m, hx1_last, hx2_zero, Nat.sub_add_cancel (by omega : 1 ≤ 3 * m)]
    rw [hx_step] at hx2_0
    exact hcol_cyc x1 (hx1_0.trans hx2_0.symm)
  -- Define r : W → W mapping v to the unique representative of comp v in I!
  have hr_ex : ∀ v : W, ∃! w : W, w ∈ I ∧ comp w = comp v := by
    intro v
    have hmemC : comp v ∈ Comps := mem_image_of_mem _ (mem_univ v)
    have h := hI_unique_comp (compEquiv.symm ⟨comp v, hmemC⟩)
    simpa using h
  let r : W → W := fun v => (hr_ex v).choose
  have hr_mem : ∀ v : W, v ∉ I → r v ∈ I := fun v _ => (hr_ex v).choose_spec.1.1
  have hr_comp : ∀ v : W, comp (r v) = comp v := fun v => (hr_ex v).choose_spec.1.2
  have hI_inj_comp : ∀ x y : W, x ∈ I → y ∈ I → comp x = comp y → x = y := by
    intro x y hx hy hc
    have h1 := (hr_ex x).choose_spec.2 x ⟨hx, rfl⟩
    have h2 := (hr_ex x).choose_spec.2 y ⟨hy, hc.symm⟩
    exact h1.trans h2.symm
  have hr_noncyc : ∀ v : W, v ∉ I → s(v, r v) ∉ cycEdges cyc := by
    intro v _ hmem
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    rw [cycEdge, Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcomp_nonconsec i (by rw [h1, h2, hr_comp])
    · exact hcomp_nonconsec i (by rw [h1, h2, hr_comp])
  -- Step 5: Apply Module 3 (Thomassen strong induction) to get cyc' and xStar ∈ I with greenDeg = 1!
  obtain ⟨cyc', hcyc'_adj, xStar, hxStar_I, hxStar_deg1⟩ :=
    hTh hn3 cyc I hI_ne hI_indep r hr_mem hr_noncyc
  -- Step 6: Lift cyc' into G to produce a cycle strictly longer than c, contradicting hlong!
  obtain ⟨v, w, hwc, hwl⟩ := lift_aux_cycle_to_longer_cycle V G u c hn3 rfl cyc hcycEdge_adj
    out hout_adj hout_not_c I r hr_mem hr_comp hI_inj_comp cyc' hcyc'_adj xStar hxStar_I hxStar_deg1
  have hle := hlong v w hwc
  omega

end MainLift

end ThomassenLift

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1.H1 := by
  intro V _ G hconn hcubic u c ⟨hcyc, hlong⟩
  exact ThomassenLift.chord_of_longest_cycle_cubic
    (fun hm e => FleischnerStiebitz.fleischner_stiebitz hm e)
    (fun hn cyc I hI_ne hI_indep r hr_mem hr_noncyc =>
      ThomassenStrongInd.exists_hamCycle_with_greenDeg_one hn cyc I hI_ne hI_indep r hr_mem hr_noncyc)
    V G hconn hcubic u c hcyc hlong
