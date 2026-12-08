import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1
import Mathlib

/-!
# Proof of the 1/3–2/3 Conjecture for Posets of Width at Most 2

Proves `OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1.H1`: every finite non-total
poset of width at most 2 has a balanced pair `(x, y)` with `Pr(x < y) ∈ [1/3, 2/3]`.

The proof proceeds by strong induction on `|P|`:
1. If `P` has a unique minimal element `m₀`, then `m₀` is a global minimum, so `σ m₀ = 1` in
   every linear extension `σ`; deleting `m₀` yields a bijection of linear extensions preserving
   all order comparisons and reduces to `|P| - 1`.
2. Otherwise `P` has two distinct minimal elements `a₁, b₁`. If `(b₁, a₁)` is not already
   balanced, by symmetry assume `Pr(b₁ < a₁) < 1/3`. Since `P` has width at most 2 and `b₁` is
   minimal, `C := {x : P | ¬ b₁ ≤ x}` is a nonempty chain `c 0 < c 1 < ... < c (m - 1)` with
   `c 0 = a₁`. Every linear extension `σ` with `σ b₁ = k + 1` places `c 0, ..., c (k - 1)` in
   positions `1, ..., k`. For `0 ≤ k < m`, swapping the adjacent incomparable elements `b₁` and
   `c k` injects `{σ | σ b₁ = k + 2}` into `{σ | σ b₁ = k + 1}`, showing that the step sizes
   `p_k = Pr(σ b₁ = k + 1)` are nonincreasing and hence all strictly less than `1/3`. Taking the
   first prefix sum `S k = ∑ j ≤ k, p_j ≥ 1/3` yields `k < m` and `Pr(b₁ < c k) = S k ∈ [1/3, 2/3]`.
-/

namespace WidthLeTwoProof

open scoped Classical

private lemma ext_mem_Icc {α : Type*} [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) (a : α) :
    1 ≤ σ a ∧ σ a ≤ Nat.card α := by
  have h : σ a ∈ Set.Icc 1 (Nat.card α) := hσ ▸ ⟨a, rfl⟩
  exact h

private lemma ext_injective {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) : Function.Injective σ := by
  haveI : Fintype α := Fintype.ofFinite α
  have himg : (Finset.univ.image σ : Finset ℕ) = Finset.Icc 1 (Fintype.card α) := by
    ext k
    have := Set.ext_iff.mp hσ k
    simpa [Nat.card_eq_fintype_card] using this
  have hcard : (Finset.univ.image σ : Finset ℕ).card = (Finset.univ : Finset α).card := by
    rw [himg]; simp
  simpa using Finset.card_image_iff.mp hcard

private lemma ext_strictMono {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) : StrictMono σ :=
  σ.monotone.strictMono_of_injective (ext_injective hσ)

private lemma ext_finite {α : Type*} [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Finite := by
  apply Set.Finite.of_finite_image (f := fun σ : α →o ℕ => (σ : α → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : α => Set.finite_Icc 1 (Nat.card α)))
    rintro _ ⟨σ, hσ, rfl⟩ x _
    exact ext_mem_Icc hσ x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private lemma ext_nonempty (α : Type*) [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Nonempty := by
  have : Finite (LinearExtension α) := inferInstanceAs (Finite α)
  haveI : Fintype (LinearExtension α) := Fintype.ofFinite (LinearExtension α)
  let e : LinearExtension α ≃o Fin (Fintype.card (LinearExtension α)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  have hc : Nat.card α = Fintype.card (LinearExtension α) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, ?_⟩, ?_⟩
  · intro a b hab
    exact Nat.add_le_add_right (Fin.val_fin_le.mpr (e.monotone (toLinearExtension.monotone hab))) 1
  · show Set.range _ = _
    ext k
    simp only [Set.mem_range, Set.mem_Icc, hc]
    constructor
    · rintro ⟨a, rfl⟩
      have := (e (toLinearExtension a)).isLt
      change 1 ≤ (e (toLinearExtension a) : ℕ) + 1 ∧
        (e (toLinearExtension a) : ℕ) + 1 ≤ Fintype.card (LinearExtension α)
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card (LinearExtension α) := by omega
      refine ⟨(e.symm ⟨k - 1, hlt⟩ : LinearExtension α), ?_⟩
      change (e (e.symm ⟨k - 1, hlt⟩) : ℕ) + 1 = k
      rw [OrderIso.apply_symm_apply]
      dsimp only
      omega

private lemma exists_minimal_le {P : Type} [Finite P] [PartialOrder P] (x : P) :
    ∃ m : P, m ≤ x ∧ ∀ z : P, z ≤ m → z = m := by
  have : Fintype P := Fintype.ofFinite P
  let s : Finset P := Finset.univ.filter (· ≤ x)
  have hs : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  obtain ⟨m, hm⟩ := s.exists_minimal hs
  have hmx : m ≤ x := (Finset.mem_filter.mp hm.1).2
  refine ⟨m, hmx, fun z hzm => ?_⟩
  have hz : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hzm hmx⟩
  exact le_antisymm hzm (hm.2 hz hzm)

private lemma balanced_of_bounds {a b : ℕ} (hb : 0 < b) (hlo : b ≤ 3 * a) (hhi : 3 * a ≤ 2 * b) :
    ((a : ℚ) / (b : ℚ)) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hbq]
    have : (b : ℚ) ≤ 3 * (a : ℚ) := by exact_mod_cast hlo
    linarith
  · rw [div_le_iff₀ hbq]
    have : 3 * (a : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast hhi
    linarith

private lemma lower_set_fin_eq {m : ℕ} {I : Finset (Fin m)}
    (hlow : ∀ i j : Fin m, i ≤ j → j ∈ I → i ∈ I) :
    I = Finset.univ.filter (fun i : Fin m => i.val < I.card) := by
  have hsub : I ⊆ Finset.univ.filter (fun i : Fin m => i.val < I.card) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)
    have hJI : J ⊆ I := fun j hj => hlow j i (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2) hi
    have hJcard : J.card = i.val + 1 := by
      have himg : J.image Fin.val = Finset.range (i.val + 1) := by
        ext t
        simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro ht
          exact ⟨⟨t, by omega⟩, by dsimp only; omega, rfl⟩
      have hinj : (J.image Fin.val).card = J.card :=
        Finset.card_image_of_injective J Fin.val_injective
      rw [← hinj, himg, Finset.card_range]
    have hle := Finset.card_le_card hJI
    omega
  have hcard_rhs : (Finset.univ.filter (fun i : Fin m => i.val < I.card)).card = I.card := by
    have hI_le : I.card ≤ m := by
      simpa using Finset.card_le_univ I
    have himg : (Finset.univ.filter (fun i : Fin m => i.val < I.card)).image Fin.val =
        Finset.range I.card := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ht
        exact ⟨⟨t, by omega⟩, ht, rfl⟩
    have hinj := Finset.card_image_of_injective
      (Finset.univ.filter (fun i : Fin m => i.val < I.card)) Fin.val_injective
    rw [← hinj, himg, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma strictMono_fin_nat_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    {i j : Fin m} (hij : i.val ≤ j.val) : f i + (j.val - i.val) ≤ f j := by
  induction hj : j.val - i.val generalizing i j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; omega
  | succ d ih =>
    have hj_pos : 0 < j.val := by omega
    let j' : Fin m := ⟨j.val - 1, by omega⟩
    have hj'_val : j'.val = j.val - 1 := rfl
    have h1 : f i + d ≤ f j' :=
      ih (i := i) (j := j') (by omega) (by omega)
    have h2 : f j' < f j := hf (Fin.lt_def.mpr (by omega))
    omega

private lemma two_min_balanced {P : Type} [Finite P] [PartialOrder P]
    (width_le_two : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)
    (a₁ b₁ : P) (ha₁ : ∀ z : P, z ≤ a₁ → z = a₁) (hb₁ : ∀ z : P, z ≤ b₁ → z = b₁)
    (hab : a₁ ≠ b₁)
    (hsmall : 3 * {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ b₁ < σ a₁}.ncard <
      ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard) :
    ∃ y : P, ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ b₁ < σ y}.ncard /
      ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have : Fintype P := Fintype.ofFinite P
  let Eall : Set (P →o ℕ) := {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}
  have hEfin : Eall.Finite := ext_finite
  have hEne : Eall.Nonempty := ext_nonempty P
  have hTpos : 0 < Eall.ncard := Set.ncard_pos hEfin |>.mpr hEne
  -- Chain C := {x : P | ¬ b₁ ≤ x}
  let C : Set P := {x : P | ¬ b₁ ≤ x}
  have ha₁C : a₁ ∈ C := fun h => hab (ha₁ b₁ h).symm
  have hb₁C : b₁ ∉ C := fun h => h le_rfl
  have hC_tot : ∀ x y : C, x ≤ y ∨ y ≤ x := by
    intro x y
    have hnx : ¬ x.1 ≤ b₁ := fun h => x.2 (le_of_eq (hb₁ x.1 h).symm)
    have hny : ¬ y.1 ≤ b₁ := fun h => y.2 (le_of_eq (hb₁ y.1 h).symm)
    have h := width_le_two b₁ x.1 y.1
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · exact absurd h1 x.2
    · exact absurd h2 hnx
    · exact absurd h3 y.2
    · exact absurd h4 hny
    · exact Or.inl h5
    · exact Or.inr h6
  let _ : LinearOrder C :=
    { toPartialOrder := inferInstance
      le_total := hC_tot
      toDecidableLE := Classical.decRel _ }
  have : Fintype C := Fintype.ofFinite C
  let m : ℕ := Fintype.card C
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨a₁, ha₁C⟩⟩
  let eC : Fin m ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  let c : Fin m → P := fun i => (eC i).1
  have hc_mem : ∀ i : Fin m, c i ∈ C := fun i => (eC i).2
  have hc_ne_b₁ : ∀ i : Fin m, c i ≠ b₁ := fun i heq => hb₁C (heq ▸ hc_mem i)
  have hc_nle_b₁ : ∀ i : Fin m, ¬ c i ≤ b₁ := fun i h => hc_ne_b₁ i (hb₁ (c i) h)
  have hc_strict : StrictMono c := fun i j hij => eC.strictMono hij
  have hc_inj : Function.Injective c := hc_strict.injective
  have hc_surj : ∀ x : P, x ∈ C → ∃ i : Fin m, c i = x := fun x hx =>
    ⟨eC.symm ⟨x, hx⟩, by simp [c]⟩
  have hc0 : c ⟨0, hm_pos⟩ = a₁ := by
    obtain ⟨j, hj⟩ := hc_surj a₁ ha₁C
    have hj0 : j = ⟨0, hm_pos⟩ := by
      by_contra hne
      have hlt : (⟨0, hm_pos⟩ : Fin m) < j := by
        rw [Fin.lt_def]
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        dsimp only
        omega
      have hclt : c ⟨0, hm_pos⟩ < a₁ := hj ▸ hc_strict hlt
      exact ne_of_lt hclt (ha₁ _ (le_of_lt hclt))
    simpa [hj0] using hj
  -- Prefix structure before b₁ for any σ ∈ Eall
  have hprefix : ∀ σ ∈ Eall,
      1 ≤ σ b₁ ∧ σ b₁ ≤ m + 1 ∧
      (∀ i : Fin m, σ (c i) < σ b₁ ↔ i.val < σ b₁ - 1) ∧
      (∀ i : Fin m, i.val < σ b₁ - 1 → σ (c i) = i.val + 1) := by
    intro σ hσ
    have hmem := ext_mem_Icc hσ
    have hinj := ext_injective hσ
    have hsm := ext_strictMono hσ
    have hb1_ge : 1 ≤ σ b₁ := (hmem b₁).1
    let B : Finset P := Finset.univ.filter (fun x : P => σ x < σ b₁)
    have hB_card : B.card = σ b₁ - 1 := by
      have himg : B.image σ = Finset.Ico 1 (σ b₁) := by
        ext t
        simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(hmem x).1, hx⟩
        · rintro ⟨ht1, ht2⟩
          have htIcc : t ∈ Set.Icc 1 (Nat.card P) := ⟨ht1, le_trans (le_of_lt ht2) (hmem b₁).2⟩
          have htr : t ∈ Set.range σ := hσ.symm ▸ htIcc
          obtain ⟨x, rfl⟩ := htr
          exact ⟨x, ht2, rfl⟩
      have hci := Finset.card_image_of_injective B hinj
      rw [← hci, himg, Nat.card_Ico]
    let I : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => σ (c i) < σ b₁)
    have hI_img : I.image c = B := by
      ext x
      simp only [I, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxC : x ∈ C := fun hle => not_le_of_gt hx (σ.monotone hle)
        obtain ⟨i, rfl⟩ := hc_surj x hxC
        exact ⟨i, hx, rfl⟩
    have hI_card : I.card = σ b₁ - 1 := by
      rw [← Finset.card_image_of_injective I hc_inj, hI_img, hB_card]
    have hb1_le : σ b₁ ≤ m + 1 := by
      have hIle : I.card ≤ m := by simpa using Finset.card_le_univ I
      omega
    have hI_low : ∀ i j : Fin m, i ≤ j → j ∈ I → i ∈ I := by
      intro i j hij hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (σ.monotone (hc_strict.monotone hij)) hj.2⟩
    have hI_eq : I = Finset.univ.filter (fun i : Fin m => i.val < σ b₁ - 1) := by
      rw [← hI_card]
      exact lower_set_fin_eq hI_low
    have hiff : ∀ i : Fin m, σ (c i) < σ b₁ ↔ i.val < σ b₁ - 1 := by
      intro i
      have := Finset.ext_iff.mp hI_eq i
      simpa [I] using this
    have hval : ∀ i : Fin m, i.val < σ b₁ - 1 → σ (c i) = i.val + 1 := by
      intro i hi
      have hcomp : StrictMono (fun j : Fin m => σ (c j)) := hsm.comp hc_strict
      have hlo : i.val + 1 ≤ σ (c i) := by
        have h0 := strictMono_fin_nat_le hcomp (i := ⟨0, hm_pos⟩) (j := i) (Nat.zero_le _)
        have h1 : 1 ≤ σ (c ⟨0, hm_pos⟩) := (hmem _).1
        dsimp only at h0
        omega
      have hhi : σ (c i) ≤ i.val + 1 := by
        let last : Fin m := ⟨σ b₁ - 2, by omega⟩
        have hlast_val : last.val = σ b₁ - 2 := rfl
        have hlast_lt : σ (c last) < σ b₁ := (hiff last).mpr (by omega)
        have hup := strictMono_fin_nat_le hcomp (i := i) (j := last) (by omega)
        omega
      omega
    exact ⟨hb1_ge, hb1_le, hiff, hval⟩
  -- Define strata E k := {σ ∈ Eall | σ b₁ = k + 1}
  let E : ℕ → Set (P →o ℕ) := fun k => {σ ∈ Eall | σ b₁ = k + 1}
  have hE_fin : ∀ k, (E k).Finite := fun k => hEfin.subset (fun _ h => h.1)
  -- Adjacent swap injection: (E (k + 1)).ncard ≤ (E k).ncard for all k < m
  have hstep : ∀ k : ℕ, k < m → (E (k + 1)).ncard ≤ (E k).ncard := by
    intro k hk
    let ck : P := c ⟨k, hk⟩
    have hck_ne : ck ≠ b₁ := hc_ne_b₁ ⟨k, hk⟩
    have hck_nle : ¬ ck ≤ b₁ := hc_nle_b₁ ⟨k, hk⟩
    let swap : (P →o ℕ) → (P →o ℕ) := fun σ =>
      if hσ : σ ∈ E (k + 1) then
        ⟨fun x => if x = b₁ then k + 1 else if x = ck then k + 2 else σ x, by
          intro x y hxy
          by_cases heq : x = y
          · subst heq; exact le_rfl
          have hlt : x < y := lt_of_le_of_ne hxy heq
          have hσall : σ ∈ Eall := hσ.1
          have hσb : σ b₁ = k + 2 := hσ.2
          have hσc : σ ck = k + 1 :=
            (hprefix σ hσall).2.2.2 ⟨k, hk⟩ (by dsimp only; rw [hσb]; omega)
          have hsm := ext_strictMono hσall
          have hinj := ext_injective hσall
          have hσlt : σ x < σ y := hsm hlt
          have hy_ne_b : y ≠ b₁ := fun hyb =>
            heq (hb₁ x (hyb ▸ hxy) |>.trans hyb.symm)
          by_cases hxb : x = b₁
          · subst hxb
            have hy_ne_c : y ≠ ck := fun hyc => by
              subst hyc; omega
            simp only [ite_true, hy_ne_b, hy_ne_c, ite_false]
            omega
          · by_cases hxc : x = ck
            · subst hxc
              have hy_ne_c : y ≠ ck := fun hyc => heq hyc.symm
              have hσy_ne : σ y ≠ k + 2 := fun h => hy_ne_b (hinj (h.trans hσb.symm))
              simp only [hck_ne, ite_true, hy_ne_b, hy_ne_c, ite_false]
              omega
            · by_cases hyc : y = ck
              · subst hyc
                simp only [hxb, hxc, hck_ne, ite_true, ite_false]
                omega
              · simp only [hxb, hxc, hy_ne_b, hyc, ite_false]
                exact le_of_lt hσlt⟩
      else σ
    have hswap_app : ∀ (σ : P →o ℕ) (hσ : σ ∈ E (k + 1)) (x : P),
        swap σ x = if x = b₁ then k + 1 else if x = ck then k + 2 else σ x := fun σ hσ x => by
      change (if h : σ ∈ E (k + 1) then _ else σ) x = _
      rw [dif_pos hσ]
      rfl
    have hmaps : Set.MapsTo swap (E (k + 1)) (E k) := by
      intro σ hσ
      have hσall : σ ∈ Eall := hσ.1
      have hσb : σ b₁ = k + 2 := hσ.2
      have hσc : σ ck = k + 1 :=
        (hprefix σ hσall).2.2.2 ⟨k, hk⟩ (by dsimp only; rw [hσb]; omega)
      have hmem := ext_mem_Icc hσall
      refine ⟨?_, ?_⟩
      · show Set.range (swap σ) = Set.Icc 1 (Nat.card P)
        ext v
        simp only [Set.mem_range, hswap_app σ hσ]
        constructor
        · rintro ⟨x, rfl⟩
          by_cases hxb : x = b₁
          · simp only [hxb, ite_true]
            exact hσc ▸ hmem ck
          · by_cases hxc : x = ck
            · rw [if_neg hxb, if_pos hxc]
              exact hσb ▸ hmem b₁
            · rw [if_neg hxb, if_neg hxc]
              exact hmem x
        · intro hv
          by_cases hv1 : v = k + 1
          · exact ⟨b₁, by simp [hv1]⟩
          · by_cases hv2 : v = k + 2
            · exact ⟨ck, by simp [hck_ne, hv2]⟩
            · have hvr : v ∈ Set.range σ := hσall.symm ▸ hv
              obtain ⟨x, rfl⟩ := hvr
              have hxb : x ≠ b₁ := fun h => hv2 (by rw [h, hσb])
              have hxc : x ≠ ck := fun h => hv1 (by rw [h, hσc])
              exact ⟨x, by simp [hxb, hxc]⟩
      · show swap σ b₁ = k + 1
        rw [hswap_app σ hσ b₁]
        simp
    have hinjOn : Set.InjOn swap (E (k + 1)) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hEq
      ext x
      have hσ₁b : σ₁ b₁ = k + 2 := hσ₁.2
      have hσ₂b : σ₂ b₁ = k + 2 := hσ₂.2
      have hσ₁c : σ₁ ck = k + 1 := (hprefix σ₁ hσ₁.1).2.2.2 ⟨k, hk⟩ (by dsimp only; rw [hσ₁b]; omega)
      have hσ₂c : σ₂ ck = k + 1 := (hprefix σ₂ hσ₂.1).2.2.2 ⟨k, hk⟩ (by dsimp only; rw [hσ₂b]; omega)
      by_cases hxb : x = b₁
      · subst hxb; exact hσ₁b.trans hσ₂b.symm
      · by_cases hxc : x = ck
        · subst hxc; exact hσ₁c.trans hσ₂c.symm
        · have hx := DFunLike.congr_fun hEq x
          rw [hswap_app σ₁ hσ₁ x, hswap_app σ₂ hσ₂ x] at hx
          simpa [hxb, hxc] using hx
    exact Set.ncard_le_ncard_of_injOn swap hmaps hinjOn (hE_fin k)
  have hE_le0 : ∀ j : ℕ, j ≤ m → (E j).ncard ≤ (E 0).ncard := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ d ih =>
      exact le_trans (hstep d (by omega)) (ih (by omega))
  -- Prefix sums S k := ∑ j ∈ Finset.range (k + 1), (E j).ncard
  let S : ℕ → ℕ := fun k => ∑ j ∈ Finset.range (k + 1), (E j).ncard
  have hsum_union : ∀ n : ℕ,
      ({σ ∈ Eall | σ b₁ ≤ n}).ncard = ∑ j ∈ Finset.range n, (E j).ncard := by
    intro n
    induction n with
    | zero =>
      have hempty : {σ ∈ Eall | σ b₁ ≤ 0} = ∅ := by
        ext σ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hσ
        have := (hprefix σ hσ).1
        omega
      rw [hempty]
      simp
    | succ d ih =>
      have hsplit : {σ ∈ Eall | σ b₁ ≤ d + 1} = {σ ∈ Eall | σ b₁ ≤ d} ∪ E d := by
        ext σ
        simp only [E, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hσ, hle⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hσ, by omega⟩
          · exact Or.inr ⟨hσ, heq⟩
        · rintro (⟨hσ, hle⟩ | ⟨hσ, heq⟩)
          · exact ⟨hσ, by omega⟩
          · exact ⟨hσ, by omega⟩
      have hdisj : Disjoint {σ ∈ Eall | σ b₁ ≤ d} (E d) := by
        rw [Set.disjoint_left]
        intro σ h1 h2
        have : σ b₁ ≤ d := h1.2
        have : σ b₁ = d + 1 := h2.2
        omega
      rw [hsplit, Set.ncard_union_eq hdisj (hEfin.subset fun _ h => h.1) (hE_fin d),
        ih, Finset.sum_range_succ]
  have hSm : S m = Eall.ncard := by
    change ∑ j ∈ Finset.range (m + 1), (E j).ncard = Eall.ncard
    rw [← hsum_union (m + 1)]
    congr 1
    ext σ
    simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro hσ
    exact (hprefix σ hσ).2.1
  have hSk_eq : ∀ (k : ℕ) (hk : k < m),
      {σ ∈ Eall | σ b₁ < σ (c ⟨k, hk⟩)}.ncard = S k := by
    intro k hk
    change _ = ∑ j ∈ Finset.range (k + 1), (E j).ncard
    rw [← hsum_union (k + 1)]
    congr 1
    ext σ
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hσ, hlt⟩
      refine ⟨hσ, ?_⟩
      have hnot : ¬ (σ (c ⟨k, hk⟩) < σ b₁) := not_lt_of_gt hlt
      have hk_not : ¬ (k < σ b₁ - 1) := mt ((hprefix σ hσ).2.2.1 ⟨k, hk⟩).mpr hnot
      have hb1 := (hprefix σ hσ).1
      omega
    · rintro ⟨hσ, hle⟩
      refine ⟨hσ, ?_⟩
      have hnot : ¬ (σ (c ⟨k, hk⟩) < σ b₁) := by
        intro hlt
        have hlt' := ((hprefix σ hσ).2.2.1 ⟨k, hk⟩).mp hlt
        dsimp only at hlt'
        omega
      have hne : σ b₁ ≠ σ (c ⟨k, hk⟩) := fun heq =>
        hc_ne_b₁ ⟨k, hk⟩ (ext_injective hσ heq.symm)
      omega
  have hS0_small : 3 * S 0 < Eall.ncard := by
    have h0 := hSk_eq 0 hm_pos
    rw [hc0] at h0
    rw [← h0]
    exact hsmall
  have hE0_eq : (E 0).ncard = S 0 := by
    simp [S]
  -- Pick least k with Eall.ncard ≤ 3 * S k
  have hex : ∃ j : ℕ, Eall.ncard ≤ 3 * S j := ⟨m, by omega⟩
  let k : ℕ := Nat.find hex
  have hk_spec : Eall.ncard ≤ 3 * S k := Nat.find_spec hex
  have hk_le_m : k ≤ m := Nat.find_min' hex (by omega)
  have hk_ne_0 : k ≠ 0 := fun h0 => by
    rw [h0] at hk_spec
    omega
  have hk_prev : 3 * S (k - 1) < Eall.ncard := by
    have hlt := Nat.find_min hex (show k - 1 < k by omega)
    omega
  have hSk_succ : S k = S (k - 1) + (E k).ncard := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    simp only [S, Finset.sum_range_succ]
    rw [← hk_eq]
  have hEk_le : (E k).ncard ≤ S 0 := by
    rw [← hE0_eq]
    exact hE_le0 k hk_le_m
  have hk_hi : 3 * S k < 2 * Eall.ncard := by omega
  have hk_lt_m : k < m := by
    by_contra hge
    have hkm : k = m := by omega
    rw [hkm, hSm] at hk_hi
    omega
  refine ⟨c ⟨k, hk_lt_m⟩, ?_⟩
  rw [hSk_eq k hk_lt_m]
  exact balanced_of_bounds hTpos hk_spec (le_of_lt hk_hi)

private lemma width_le_two_balanced :
    ∀ (n : ℕ) (P : Type) [Finite P] [PartialOrder P],
      Nat.card P = n →
      ¬ Std.Total (α := P) (· ≤ ·) →
      (∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) →
      ∃ x y : P,
        ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard /
          ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) ∈
        Set.Icc (1 / 3) (2 / 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard not_total width_le_two
    have : Fintype P := Fintype.ofFinite P
    let Eall : Set (P →o ℕ) := {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}
    have hEfin : Eall.Finite := ext_finite
    have hEne : Eall.Nonempty := ext_nonempty P
    have hTpos : 0 < Eall.ncard := Set.ncard_pos hEfin |>.mpr hEne
    -- Extract an incomparable pair from ¬ Std.Total
    have hinc : ∃ u v : P, ¬ u ≤ v ∧ ¬ v ≤ u := by
      by_contra h
      push Not at h
      exact not_total ⟨fun a b => by
        by_cases hab : a ≤ b
        · exact Or.inl hab
        · exact Or.inr (h a b hab)⟩
    obtain ⟨u, v, huv, hvu⟩ := hinc
    let M : Set P := {x : P | ∀ z : P, z ≤ x → z = x}
    by_cases htwo : ∃ a₁ ∈ M, ∃ b₁ ∈ M, a₁ ≠ b₁
    · obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := htwo
      let A : Set (P →o ℕ) := {σ ∈ Eall | σ b₁ < σ a₁}
      let B : Set (P →o ℕ) := {σ ∈ Eall | σ a₁ < σ b₁}
      have hAB : A.ncard + B.ncard = Eall.ncard := by
        have hdisj : Disjoint A B := by
          rw [Set.disjoint_left]
          intro σ h1 h2
          exact lt_asymm h1.2 h2.2
        have hunion : A ∪ B = Eall := by
          ext σ
          simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            have hne : σ b₁ ≠ σ a₁ := fun heq => hab (ext_injective h heq).symm
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hgt⟩
        rw [← Set.ncard_union_eq hdisj (hEfin.subset fun _ h => h.1) (hEfin.subset fun _ h => h.1),
          hunion]
      by_cases hlo : 3 * A.ncard < Eall.ncard
      · obtain ⟨y, hy⟩ := two_min_balanced width_le_two a₁ b₁ ha₁ hb₁ hab hlo
        exact ⟨b₁, y, hy⟩
      · by_cases hhi : 2 * Eall.ncard < 3 * A.ncard
        · have hB_small : 3 * B.ncard < Eall.ncard := by omega
          obtain ⟨y, hy⟩ := two_min_balanced width_le_two b₁ a₁ hb₁ ha₁ hab.symm hB_small
          exact ⟨a₁, y, hy⟩
        · refine ⟨b₁, a₁, ?_⟩
          change ((A.ncard : ℚ) / (Eall.ncard : ℚ)) ∈ Set.Icc (1 / 3) (2 / 3)
          exact balanced_of_bounds hTpos (by omega) (by omega)
    · -- Unique minimal element m₀
      obtain ⟨m₀, _, hm₀⟩ := exists_minimal_le u
      have hm₀_le : ∀ x : P, m₀ ≤ x := by
        intro x
        obtain ⟨m, hmx, hm⟩ := exists_minimal_le x
        have heq : m = m₀ := by
          by_contra hne
          exact htwo ⟨m, hm, m₀, hm₀, hne⟩
        exact heq ▸ hmx
      let P' : Type := {x : P // x ≠ m₀}
      have : Fintype P' := Fintype.ofFinite P'
      have hcard_eq : Nat.card P = Nat.card P' + 1 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        change Fintype.card P = Fintype.card {x : P // ¬ x = m₀} + 1
        have h1 := Fintype.card_subtype_compl (p := fun x : P => x = m₀)
        have h2 : Fintype.card {x : P // x = m₀} = 1 := Fintype.card_unique
        have h3 : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨m₀⟩
        omega
      have hcard_lt : Nat.card P' < n := by omega
      have hu_ne : u ≠ m₀ := fun h => huv (h ▸ hm₀_le v)
      have hv_ne : v ≠ m₀ := fun h => hvu (h ▸ hm₀_le u)
      have hnot_total' : ¬ Std.Total (α := P') (· ≤ ·) := fun ht => by
        rcases ht.total ⟨u, hu_ne⟩ ⟨v, hv_ne⟩ with h1 | h2
        · exact huv h1
        · exact hvu h2
      have hwidth' : ∀ a b c : P', a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b :=
        fun a b c => width_le_two a.1 b.1 c.1
      obtain ⟨x', y', hbal'⟩ := ih (Nat.card P') hcard_lt P' rfl hnot_total' hwidth'
      let Eall' : Set (P' →o ℕ) := {τ : P' →o ℕ | Set.range τ = Set.Icc 1 (Nat.card P')}
      have hEfin' : Eall'.Finite := ext_finite
      -- Every σ ∈ Eall satisfies σ m₀ = 1
      have hσm₀ : ∀ σ ∈ Eall, σ m₀ = 1 := by
        intro σ hσ
        have h1mem : (1 : ℕ) ∈ Set.Icc 1 (Nat.card P) := ⟨le_rfl, by omega⟩
        obtain ⟨z, hz⟩ : (1 : ℕ) ∈ Set.range σ := hσ.symm ▸ h1mem
        have hle : σ m₀ ≤ σ z := σ.monotone (hm₀_le z)
        have hge : 1 ≤ σ m₀ := (ext_mem_Icc hσ m₀).1
        omega
      -- Bijection f : Eall → Eall'
      let f : (P →o ℕ) → (P' →o ℕ) := fun σ =>
        ⟨fun x => σ x.1 - 1, fun a b hab => Nat.sub_le_sub_right (σ.monotone hab) 1⟩
      have hf_app : ∀ (σ : P →o ℕ) (x : P'), f σ x = σ x.1 - 1 := fun _ _ => rfl
      have hf_maps : Set.MapsTo f Eall Eall' := by
        intro σ hσ
        show Set.range (f σ) = Set.Icc 1 (Nat.card P')
        have hm1 := hσm₀ σ hσ
        have hinj := ext_injective hσ
        have hmem := ext_mem_Icc hσ
        ext k
        simp only [Set.mem_range, hf_app, Set.mem_Icc]
        constructor
        · rintro ⟨x, rfl⟩
          have hne : σ x.1 ≠ 1 := fun h => x.2 (hinj (h.trans hm1.symm))
          have hx := hmem x.1
          omega
        · rintro ⟨hk1, hk2⟩
          have hkmem : k + 1 ∈ Set.Icc 1 (Nat.card P) := ⟨by omega, by omega⟩
          obtain ⟨x, hx⟩ : k + 1 ∈ Set.range σ := hσ.symm ▸ hkmem
          have hx_ne : x ≠ m₀ := fun h => by rw [h, hm1] at hx; omega
          exact ⟨⟨x, hx_ne⟩, by dsimp only; omega⟩
      have hf_inj : Set.InjOn f Eall := by
        intro σ₁ hσ₁ σ₂ hσ₂ hEq
        ext x
        by_cases hxm : x = m₀
        · subst hxm; exact (hσm₀ σ₁ hσ₁).trans (hσm₀ σ₂ hσ₂).symm
        · have h1 := DFunLike.congr_fun hEq ⟨x, hxm⟩
          rw [hf_app, hf_app] at h1
          dsimp only at h1
          have hne₁ : σ₁ x ≠ 1 := fun h => hxm (ext_injective hσ₁ (h.trans (hσm₀ σ₁ hσ₁).symm))
          have hne₂ : σ₂ x ≠ 1 := fun h => hxm (ext_injective hσ₂ (h.trans (hσm₀ σ₂ hσ₂).symm))
          have hg₁ := (ext_mem_Icc hσ₁ x).1
          have hg₂ := (ext_mem_Icc hσ₂ x).1
          omega
      have hf_surj : Set.SurjOn f Eall Eall' := by
        intro τ hτ
        have hτmem := ext_mem_Icc hτ
        let σ : P →o ℕ :=
          ⟨fun x => if h : x = m₀ then 1 else τ ⟨x, h⟩ + 1, by
            intro a b hab
            by_cases ha : a = m₀
            · simp only [ha, dif_pos]
              by_cases hb : b = m₀
              · simp [hb]
              · simp [hb]
            · have hb : b ≠ m₀ := fun hbm => ha (le_antisymm (hbm ▸ hab) (hm₀_le a))
              simp only [ha, hb, dif_neg, not_false_eq_true]
              exact Nat.add_le_add_right (τ.monotone hab) 1⟩
        have hσ_app : ∀ x : P, σ x = if h : x = m₀ then 1 else τ ⟨x, h⟩ + 1 := fun _ => rfl
        have hσE : σ ∈ Eall := by
          show Set.range σ = Set.Icc 1 (Nat.card P)
          ext k
          simp only [Set.mem_range, hσ_app, Set.mem_Icc]
          constructor
          · rintro ⟨x, rfl⟩
            by_cases hx : x = m₀
            · simp only [hx, dif_pos]; omega
            · simp only [hx, dif_neg, not_false_eq_true]
              have := hτmem ⟨x, hx⟩
              omega
          · rintro ⟨hk1, hk2⟩
            by_cases hk : k = 1
            · exact ⟨m₀, by simp [hk]⟩
            · have hk' : k - 1 ∈ Set.Icc 1 (Nat.card P') := ⟨by omega, by omega⟩
              obtain ⟨x, hx⟩ : k - 1 ∈ Set.range τ := hτ.symm ▸ hk'
              refine ⟨x.1, ?_⟩
              simp only [x.2, dif_neg, not_false_eq_true]
              rw [Subtype.eta, hx]
              omega
        refine ⟨σ, hσE, ?_⟩
        ext x
        rw [hf_app, hσ_app]
        simp [x.2]
      have hcard_all : Eall.ncard = Eall'.ncard := by
        have h1 : Eall.ncard ≤ Eall'.ncard := Set.ncard_le_ncard_of_injOn f hf_maps hf_inj hEfin'
        have h2 : Eall'.ncard ≤ Eall.ncard := by
          rw [← hf_surj.image_eq_of_mapsTo hf_maps]
          exact Set.ncard_image_le hEfin
        exact le_antisymm h1 h2
      have hlt_iff : ∀ σ ∈ Eall, σ x'.1 < σ y'.1 ↔ f σ x' < f σ y' := by
        intro σ hσ
        have hm1 := hσm₀ σ hσ
        have hinj := ext_injective hσ
        have hx_ne : σ x'.1 ≠ 1 := fun h => x'.2 (hinj (h.trans hm1.symm))
        have hy_ne : σ y'.1 ≠ 1 := fun h => y'.2 (hinj (h.trans hm1.symm))
        have hx1 := (ext_mem_Icc hσ x'.1).1
        have hy1 := (ext_mem_Icc hσ y'.1).1
        rw [hf_app, hf_app]
        omega
      have hcard_lt_set :
          {σ ∈ Eall | σ x'.1 < σ y'.1}.ncard = {τ ∈ Eall' | τ x' < τ y'}.ncard := by
        let S1 := {σ ∈ Eall | σ x'.1 < σ y'.1}
        let S2 := {τ ∈ Eall' | τ x' < τ y'}
        have hm1 : Set.MapsTo f S1 S2 := fun σ hσ =>
          ⟨hf_maps hσ.1, (hlt_iff σ hσ.1).mp hσ.2⟩
        have hi1 : Set.InjOn f S1 := hf_inj.mono (fun _ h => h.1)
        have hs1 : Set.SurjOn f S1 S2 := by
          intro τ hτ
          obtain ⟨σ, hσE, rfl⟩ := hf_surj hτ.1
          exact ⟨σ, ⟨hσE, (hlt_iff σ hσE).mpr hτ.2⟩, rfl⟩
        have hle1 : S1.ncard ≤ S2.ncard :=
          Set.ncard_le_ncard_of_injOn f hm1 hi1 (hEfin'.subset fun _ h => h.1)
        have hle2 : S2.ncard ≤ S1.ncard := by
          rw [← hs1.image_eq_of_mapsTo hm1]
          exact Set.ncard_image_le (hEfin.subset fun _ h => h.1)
        exact le_antisymm hle1 hle2
      refine ⟨x'.1, y'.1, ?_⟩
      change ({σ ∈ Eall | σ x'.1 < σ y'.1}.ncard / Eall.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3)
      rw [hcard_lt_set, hcard_all]
      exact hbal'

end WidthLeTwoProof

theorem OMA.solution :
    OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1.H1 := by
  intro P _ _ not_total _rigid _no_small_LR width_le_two total_ext total_ext_def
  have hEq : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := by
    ext σ
    exact total_ext_def σ
  rw [hEq]
  exact WidthLeTwoProof.width_le_two_balanced (Nat.card P) P rfl not_total width_le_two
