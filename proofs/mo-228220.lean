import OMAStatements.S_mo_228220
import Mathlib

/-!
# Proof of MO 228220: Monotone self-maps of a chain, the unary case

Establishes the bijection between monotone maps `Fin (n + 1) → Fin (n + 1)` and `(n + 1)`-subsets
of `Fin (2 * n + 1)` via `i ↦ f i + i`, yielding `((2 * n + 1).choose n)` for all `n`.
-/

open Finset

private lemma strictMono_add_le {n m : ℕ} (e : Fin m → ℕ) (he : StrictMono e)
    (hle : ∀ k, e k ≤ n) (i : Fin m) : i.1 ≤ e i ∧ e i + (m - 1 - i.1) ≤ n := by
  have h1 : ∀ a : ℕ, ∀ ha : a < m, a ≤ e ⟨a, ha⟩ := by
    intro a
    induction a with
    | zero => intro _; omega
    | succ a ih =>
      intro ha
      have ha' : a < m := by omega
      have hlt : e ⟨a, ha'⟩ < e ⟨a + 1, ha⟩ := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
      have := ih ha'
      omega
  have h2 : ∀ d : ℕ, ∀ i : Fin m, ∀ hi : i.1 + d < m, e i + d ≤ e ⟨i.1 + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; simp
    | succ d ih =>
      intro i hi
      have hi' : i.1 + d < m := by omega
      have hlt : e ⟨i.1 + d, hi'⟩ < e ⟨i.1 + (d + 1), hi⟩ :=
        he (Fin.mk_lt_mk.mpr (by omega))
      have := ih i hi'
      omega
  refine ⟨h1 i.1 i.2, ?_⟩
  have htop := h2 (m - 1 - i.1) i (by omega)
  have hlast := hle ⟨i.1 + (m - 1 - i.1), by omega⟩
  omega

theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n _
  let M : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.filter (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)
  let P : Finset (Finset (Fin (2 * n + 1))) :=
    Finset.powersetCard (n + 1) (Finset.univ : Finset (Fin (2 * n + 1)))
  let φ : (Fin (n + 1) → Fin (n + 1)) → Finset (Fin (2 * n + 1)) :=
    fun f => Finset.univ.image (fun i : Fin (n + 1) => ⟨(f i).1 + i.1, by omega⟩)
  have hcard : M.card = P.card := by
    refine Finset.card_bij (fun f _ => φ f) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hfmono := hf.2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hij' : (f i).1 + i.1 = (f j).1 + j.1 := congrArg Fin.val hij
        rcases lt_trichotomy i j with hlt | heq | hgt
        · have : (f i).1 ≤ (f j).1 := hfmono i j hlt.le
          have : i.1 < j.1 := hlt
          omega
        · exact heq
        · have : (f j).1 ≤ (f i).1 := hfmono j i hgt.le
          have : j.1 < i.1 := hgt
          omega
    · intro f hf g hg hfg
      rw [Finset.mem_filter] at hf hg
      by_contra hne
      have hex : ∃ k : ℕ, ∃ h : k < n + 1, f ⟨k, h⟩ ≠ g ⟨k, h⟩ := by
        by_contra h
        push Not at h
        exact hne (funext fun x => h x.1 x.2)
      let i0 : ℕ := Nat.find hex
      have hi0 : ∃ h : i0 < n + 1, f ⟨i0, h⟩ ≠ g ⟨i0, h⟩ := Nat.find_spec hex
      obtain ⟨hi0lt, hi0ne⟩ := hi0
      have hmin : ∀ k : Fin (n + 1), k.1 < i0 → f k = g k := by
        intro k hk
        by_contra hk'
        exact Nat.find_min hex hk ⟨k.2, hk'⟩
      let i : Fin (n + 1) := ⟨i0, hi0lt⟩
      have hi_val : i.1 = i0 := rfl
      have hmem_f : (⟨(f i).1 + i.1, by omega⟩ : Fin (2 * n + 1)) ∈ φ g := by
        rw [← hfg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hmem_g : (⟨(g i).1 + i.1, by omega⟩ : Fin (2 * n + 1)) ∈ φ f := by
        rw [hfg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [Finset.mem_image] at hmem_f hmem_g
      obtain ⟨j, _, hj⟩ := hmem_f
      obtain ⟨k, _, hk⟩ := hmem_g
      have hj' : (g j).1 + j.1 = (f i).1 + i.1 := by
        simpa only [Fin.val_mk] using congrArg Fin.val hj
      have hk' : (f k).1 + k.1 = (g i).1 + i.1 := by
        simpa only [Fin.val_mk] using congrArg Fin.val hk
      rcases lt_trichotomy (f i).1 (g i).1 with hlt | heq | hgt
      · have hji : j.1 < i.1 := by
          by_contra hge
          have hij : i ≤ j := Fin.le_def.mpr (not_lt.mp hge)
          have hle : i.1 ≤ j.1 := not_lt.mp hge
          have hgij : (g i).1 ≤ (g j).1 := hg.2 i j hij
          linarith
        have hgj := hmin j (by rw [← hi_val]; exact hji)
        have hfji : (f j).1 ≤ (f i).1 := hf.2 j i (Fin.le_def.mpr hji.le)
        rw [hgj] at hfji
        linarith
      · exact hi0ne (Fin.ext heq)
      · have hki : k.1 < i.1 := by
          by_contra hge
          have hik : i ≤ k := Fin.le_def.mpr (not_lt.mp hge)
          have hle : i.1 ≤ k.1 := not_lt.mp hge
          have hfik : (f i).1 ≤ (f k).1 := hf.2 i k hik
          linarith
        have hfk := hmin k (by rw [← hi_val]; exact hki)
        have hgk : (g k).1 ≤ (g i).1 := hg.2 k i (Fin.le_def.mpr hki.le)
        rw [← hfk] at hgk
        linarith
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let e := S.orderEmbOfFin hS.2
      have he : StrictMono (fun i : Fin (n + 1) => (e i).1) := fun i j hij => e.strictMono hij
      have hbounds := fun i =>
        strictMono_add_le (n := 2 * n) (fun k => (e k).1) he (fun k => by have := (e k).2; omega) i
      let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨(e i).1 - i.1, by have := (hbounds i).2; omega⟩
      refine ⟨f, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i j hij
        show (e i).1 - i.1 ≤ (e j).1 - j.1
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hijlt : i.1 < j.1 := hlt
          have hd : ∀ d : ℕ, ∀ i : Fin (n + 1), ∀ hi : i.1 + d < n + 1,
              (e i).1 + d ≤ (e ⟨i.1 + d, hi⟩).1 := by
            intro d
            induction d with
            | zero => intro i hi; simp
            | succ d ih =>
              intro i hi
              have hi' : i.1 + d < n + 1 := by omega
              have hlt : (e ⟨i.1 + d, hi'⟩).1 < (e ⟨i.1 + (d + 1), hi⟩).1 :=
                he (Fin.mk_lt_mk.mpr (by omega))
              have := ih i hi'
              omega
          have h1 := hd (j.1 - i.1) i (by omega)
          have h2 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j :=
            Fin.ext (show i.1 + (j.1 - i.1) = j.1 by omega)
          rw [h2] at h1
          have hbi := (hbounds i).1
          omega
      · refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨i, _, rfl⟩ := hx
          have hbi := (hbounds i).1
          have hfi : (f i).1 = (e i).1 - i.1 := rfl
          have heq : (⟨(f i).1 + i.1, by omega⟩ : Fin (2 * n + 1)) = e i :=
            Fin.ext (by simp only [hfi]; omega)
          rw [heq]
          exact Finset.orderEmbOfFin_mem S hS.2 i
        · rw [hS.2, Finset.card_image_of_injective]
          · simp
          · intro i j hij
            have hbi := (hbounds i).1
            have hbj := (hbounds j).1
            have hfi : (f i).1 = (e i).1 - i.1 := rfl
            have hfj : (f j).1 = (e j).1 - j.1 := rfl
            have hij' : (f i).1 + i.1 = (f j).1 + j.1 := congrArg Fin.val hij
            rw [hfi, hfj] at hij'
            exact e.injective (Fin.ext (by omega))
  rw [hcard]
  simp only [P, Finset.card_powersetCard, Finset.card_fin]
  have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
    rwa [show 2 * n + 1 - n = n + 1 by omega] at this
  exact hsymm
