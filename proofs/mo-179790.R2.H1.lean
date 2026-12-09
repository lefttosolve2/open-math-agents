import OMAReductions.R_mo_179790_R2
import Mathlib

namespace RoddyProof

open scoped Classical
open OMA.S_mo_179790

private lemma nonempty_of_fpp {α : Type*} [Preorder α] (h : FPP α) : Nonempty α := by
  obtain ⟨x, _⟩ := h OrderHom.id
  exact ⟨x⟩

private lemma fpp_retract {α : Type*} [PartialOrder α] (hα : FPP α)
    (r : α →o α) (hr : ∀ a, r (r a) = r a) :
    FPP { a : α // r a = a } := by
  intro φ
  let ψ : α →o α :=
    { toFun := fun a => (φ ⟨r a, hr a⟩).1
      monotone' := fun a b hab => φ.monotone (r.monotone hab) }
  obtain ⟨a, ha⟩ := hα ψ
  have ha' : (φ ⟨r a, hr a⟩).1 = a := ha
  have hra : r a = a := by
    have hmem := (φ ⟨r a, hr a⟩).2
    rw [ha'] at hmem
    exact hmem
  refine ⟨⟨a, hra⟩, Subtype.ext ?_⟩
  have harg : (⟨r a, hr a⟩ : { x : α // r x = x }) = ⟨a, hra⟩ := Subtype.ext hra
  rw [harg] at ha'
  exact ha'

private lemma exists_fixed_ge {Q : Type*} [PartialOrder Q] (hQ : FPP Q)
    (φ : Q →o Q) {q : Q} (hq : q ≤ φ q) :
    ∃ y : Q, q ≤ y ∧ φ y = y := by
  let ρ : Q →o Q :=
    { toFun := fun u => if q ≤ u then u else q
      monotone' := by
        intro u v huv
        dsimp
        split_ifs with hu hv hv
        · exact huv
        · exact absurd (hu.trans huv) hv
        · exact hv
        · exact le_rfl }
  have hq_le_ρ : ∀ u, q ≤ ρ u := by
    intro u
    change q ≤ if q ≤ u then u else q
    split_ifs with hu
    · exact hu
    · exact le_rfl
  obtain ⟨y, hy⟩ := hQ (φ.comp ρ)
  have hy' : φ (ρ y) = y := hy
  have hqy : q ≤ y := by
    calc q ≤ φ q := hq
      _ ≤ φ (ρ y) := φ.monotone (hq_le_ρ y)
      _ = y := hy'
  have hρy : ρ y = y := if_pos hqy
  rw [hρy] at hy'
  exact ⟨y, hqy, hy'⟩

private lemma exists_fixed_le {Q : Type*} [PartialOrder Q] (hQ : FPP Q)
    (φ : Q →o Q) {q : Q} (hq : φ q ≤ q) :
    ∃ y : Q, y ≤ q ∧ φ y = y := by
  let lam : Q →o Q :=
    { toFun := fun u => if u ≤ q then u else q
      monotone' := by
        intro u v huv
        dsimp
        split_ifs with hu hv hv
        · exact huv
        · exact hu
        · exact absurd (huv.trans hv) hu
        · exact le_rfl }
  have hlam_le_q : ∀ u, lam u ≤ q := by
    intro u
    change (if u ≤ q then u else q) ≤ q
    split_ifs with hu
    · exact hu
    · exact le_rfl
  obtain ⟨y, hy⟩ := hQ (φ.comp lam)
  have hy' : φ (lam y) = y := hy
  have hyq : y ≤ q := by
    calc y = φ (lam y) := hy'.symm
      _ ≤ φ q := φ.monotone (hlam_le_q y)
      _ ≤ q := hq
  have hlamy : lam y = y := if_pos hyq
  rw [hlamy] at hy'
  exact ⟨y, hyq, hy'⟩

private def IsUpChain {α : Type*} [Preorder α] {n : ℕ} (c : Fin (n + 1) → α) : Prop :=
  ∀ i : Fin n, if Even i.1 then c i.castSucc ≤ c i.succ else c i.succ ≤ c i.castSucc

private lemma append_step_upChain {α : Type*} [Preorder α] {n : ℕ}
    {c : Fin (n + 1) → α} (hc : IsUpChain c) {v : α}
    (hstep : c (Fin.last n) ≤ v ∨ v ≤ c (Fin.last n)) :
    ∃ (m : ℕ) (c' : Fin (m + 1) → α),
      c' 0 = c 0 ∧ c' (Fin.last m) = v ∧ IsUpChain c' := by
  let w := c (Fin.last n)
  let ext1 : Fin (n + 2) → α := Fin.snoc (α := fun _ => α) c v
  have hext1_0 : ext1 0 = c 0 := by simp [ext1]
  have hext1_last : ext1 (Fin.last (n + 1)) = v := by
    simp [ext1]
  by_cases hev : Even n
  · rcases hstep with hwv | hvw
    · refine ⟨n + 1, ext1, hext1_0, hext1_last, ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last, if_pos hev]
        have h1 : ext1 (Fin.last n).castSucc = w := by simp [ext1, w]
        have h2 : ext1 (Fin.last n).succ = v := by
          rw [Fin.succ_last]; exact hext1_last
        rw [h1, h2]; exact hwv
      · intro j
        have h1 : ext1 j.castSucc.castSucc = c j.castSucc := by simp [ext1]
        have h2 : ext1 j.castSucc.succ = c j.succ := by
          dsimp [ext1]
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [Fin.val_castSucc, h1, h2]
        exact hc j
    · let c1 : Fin (n + 2) → α := Fin.snoc (α := fun _ => α) c w
      have hc1 : IsUpChain c1 := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.val_last, if_pos hev]
          have h1 : c1 (Fin.last n).castSucc = w := by simp [c1, w]
          have h2 : c1 (Fin.last n).succ = w := by rw [Fin.succ_last]; simp [c1]
          rw [h1, h2]
        · intro j
          have h1 : c1 j.castSucc.castSucc = c j.castSucc := by simp [c1]
          have h2 : c1 j.castSucc.succ = c j.succ := by
            dsimp [c1]
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
          rw [Fin.val_castSucc, h1, h2]; exact hc j
      let c2 : Fin (n + 3) → α := Fin.snoc (α := fun _ => α) c1 v
      refine ⟨n + 2, c2, ?_, by simp [c2], ?_⟩
      · simp [c2, c1]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hnot_ev : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hev
          simp only [Fin.val_last, if_neg hnot_ev]
          have h1 : c2 (Fin.last (n + 1)).castSucc = w := by simp [c2, c1, w]
          have h2 : c2 (Fin.last (n + 1)).succ = v := by rw [Fin.succ_last]; simp [c2]
          rw [h1, h2]; exact hvw
        · intro j
          have h1 : c2 j.castSucc.castSucc = c1 j.castSucc := by simp [c2]
          have h2 : c2 j.castSucc.succ = c1 j.succ := by
            dsimp [c2]
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
          rw [Fin.val_castSucc, h1, h2]; exact hc1 j
  · rcases hstep with hwv | hvw
    · let c1 : Fin (n + 2) → α := Fin.snoc (α := fun _ => α) c w
      have hc1 : IsUpChain c1 := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.val_last, if_neg hev]
          have h1 : c1 (Fin.last n).castSucc = w := by simp [c1, w]
          have h2 : c1 (Fin.last n).succ = w := by rw [Fin.succ_last]; simp [c1]
          rw [h1, h2]
        · intro j
          have h1 : c1 j.castSucc.castSucc = c j.castSucc := by simp [c1]
          have h2 : c1 j.castSucc.succ = c j.succ := by
            dsimp [c1]
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
          rw [Fin.val_castSucc, h1, h2]; exact hc j
      let c2 : Fin (n + 3) → α := Fin.snoc (α := fun _ => α) c1 v
      refine ⟨n + 2, c2, ?_, by simp [c2], ?_⟩
      · simp [c2, c1]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hev1 : Even (n + 1) := Nat.even_add_one.mpr hev
          simp only [Fin.val_last, if_pos hev1]
          have h1 : c2 (Fin.last (n + 1)).castSucc = w := by simp [c2, c1, w]
          have h2 : c2 (Fin.last (n + 1)).succ = v := by rw [Fin.succ_last]; simp [c2]
          rw [h1, h2]; exact hwv
        · intro j
          have h1 : c2 j.castSucc.castSucc = c1 j.castSucc := by simp [c2]
          have h2 : c2 j.castSucc.succ = c1 j.succ := by
            dsimp [c2]
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
          rw [Fin.val_castSucc, h1, h2]; exact hc1 j
    · refine ⟨n + 1, ext1, hext1_0, hext1_last, ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.val_last, if_neg hev]
        have h1 : ext1 (Fin.last n).castSucc = w := by simp [ext1, w]
        have h2 : ext1 (Fin.last n).succ = v := by
          rw [Fin.succ_last]; exact hext1_last
        rw [h1, h2]; exact hvw
      · intro j
        have h1 : ext1 j.castSucc.castSucc = c j.castSucc := by simp [ext1]
        have h2 : ext1 j.castSucc.succ = c j.succ := by
          dsimp [ext1]
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [Fin.val_castSucc, h1, h2]; exact hc j

private lemma exists_upChain_of_fpp {R : Type*} [PartialOrder R] (hR : FPP R) (u v : R) :
    ∃ (n : ℕ) (c : Fin (n + 1) → R), c 0 = u ∧ c (Fin.last n) = v ∧ IsUpChain c := by
  let Conn : R → Prop := fun y =>
    ∃ (n : ℕ) (c : Fin (n + 1) → R), c 0 = u ∧ c (Fin.last n) = y ∧ IsUpChain c
  have hu : Conn u := ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  have hclosed : ∀ {x y : R}, Conn x → (x ≤ y ∨ y ≤ x) → Conn y := by
    rintro x y ⟨n, c, hc0, hcl, hc⟩ hxy
    rw [← hcl] at hxy
    obtain ⟨m, c', h0', hl', hc'⟩ := append_step_upChain hc hxy
    exact ⟨m, c', h0'.trans hc0, hl', hc'⟩
  by_contra hnv
  let φ : R →o R :=
    { toFun := fun x => if Conn x then v else u
      monotone' := by
        intro x y hxy
        dsimp
        split_ifs with hx hy hy
        · exact le_rfl
        · exact absurd (hclosed hx (Or.inl hxy)) hy
        · exact absurd (hclosed hy (Or.inr hxy)) hx
        · exact le_rfl }
  obtain ⟨x, hx⟩ := hR φ
  have hx' : (if Conn x then v else u) = x := hx
  split_ifs at hx' with hcx
  · subst hx'; exact hnv hcx
  · subst hx'; exact hcx hu

private def iterHom {P : Type*} [Preorder P] (φ : P →o P) : ℕ → (P →o P)
  | 0 => OrderHom.id
  | k + 1 => φ.comp (iterHom φ k)

private lemma iterHom_zero {P : Type*} [Preorder P] (φ : P →o P) (p : P) :
    iterHom φ 0 p = p := rfl

private lemma iterHom_succ {P : Type*} [Preorder P] (φ : P →o P) (k : ℕ) (p : P) :
    iterHom φ (k + 1) p = φ (iterHom φ k p) := rfl

private lemma iterHom_add {P : Type*} [Preorder P] (φ : P →o P) (a b : ℕ) (p : P) :
    iterHom φ (a + b) p = iterHom φ a (iterHom φ b p) := by
  induction a with
  | zero => simp [iterHom]
  | succ a ih =>
    rw [Nat.succ_add, iterHom_succ, iterHom_succ, ih]

private lemma iterHom_mono_map {P : Type*} [Preorder P] {φ ψ : P →o P}
    (h : ∀ p, φ p ≤ ψ p) (k : ℕ) {p q : P} (hpq : p ≤ q) :
    iterHom φ k p ≤ iterHom ψ k q := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
    calc φ (iterHom φ k p) ≤ φ (iterHom ψ k q) := φ.monotone ih
      _ ≤ ψ (iterHom ψ k q) := h _

private lemma iterHom_idempotent {P : Type*} [Fintype P] [PartialOrder P]
    (_hm : 1 ≤ Fintype.card P) (φ : P →o P) (p : P) :
    let K := Fintype.card P * Nat.factorial (Fintype.card P)
    iterHom φ K (iterHom φ K p) = iterHom φ K p := by
  intro K
  set m := Fintype.card P
  have hK_ge_m : m ≤ K := Nat.le_mul_of_pos_right m (Nat.factorial_pos m)
  have hlt : m < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (m + 1) => iterHom φ t.1 p) hlt
  have hwlog : ∃ a b : ℕ, a < b ∧ b ≤ m ∧ iterHom φ a p = iterHom φ b p := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt' | hgt'
    · exact ⟨i.1, j.1, hlt', Nat.lt_succ_iff.mp j.2, hij_eq⟩
    · exact ⟨j.1, i.1, hgt', Nat.lt_succ_iff.mp i.2, hij_eq.symm⟩
  obtain ⟨a, b, hab, hbm, heq⟩ := hwlog
  let d := b - a
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ m := by omega
  have ha_le_K : a ≤ K := by omega
  have hd_dvd_K : d ∣ K :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hd_pos hd_le) m
  obtain ⟨s, hs⟩ := hd_dvd_K
  have hstep : ∀ t, a ≤ t → iterHom φ (t + d) p = iterHom φ t p := by
    intro t hta
    have ht_eq : t + d = (t - a) + b := by omega
    have ht_eq2 : t = (t - a) + a := by omega
    rw [ht_eq, iterHom_add, ← heq, ← iterHom_add, ← ht_eq2]
  have hmul : ∀ u t, a ≤ t → iterHom φ (t + d * u) p = iterHom φ t p := by
    intro u
    induction u with
    | zero => intro t _; simp
    | succ u ih =>
      intro t hta
      have h1 : t + d * (u + 1) = (t + d * u) + d := by ring
      rw [h1, hstep (t + d * u) (by omega), ih t hta]
  rw [← iterHom_add]
  have hKK : K + K = K + d * s := by rw [← hs]
  rw [hKK]
  exact hmul s K ha_le_K

private lemma iterHom_nice_fix {P : Type*} [Fintype P] [PartialOrder P]
    (hm : 1 ≤ Fintype.card P) (φ : P →o P) {p : P} :
    let K := Fintype.card P * Nat.factorial (Fintype.card P)
    iterHom φ (K + 1) p = p → iterHom φ K p = p ∧ φ p = p := by
  intro K hp
  have hidem := iterHom_idempotent hm φ p
  dsimp at hidem
  have hr : iterHom φ K p = p := by
    calc iterHom φ K p = iterHom φ K (iterHom φ (K + 1) p) := by rw [hp]
      _ = iterHom φ (K + (K + 1)) p := (iterHom_add φ K (K + 1) p).symm
      _ = φ (iterHom φ (K + K) p) := by
          have : K + (K + 1) = 1 + (K + K) := by ring
          rw [this, iterHom_add]; rfl
      _ = φ (iterHom φ K p) := by rw [iterHom_add, hidem]
      _ = p := hp
  exact ⟨hr, by simpa [iterHom_succ, hr] using hp⟩

private lemma iterHom_nice_flat_ge {P : Type*} [Fintype P] [PartialOrder P]
    (hm : 1 ≤ Fintype.card P) (φ : P →o P) {u : P} :
    let K := Fintype.card P * Nat.factorial (Fintype.card P)
    iterHom φ K u = u → u ≤ iterHom φ (K + 1) u → iterHom φ (K + 1) u = u := by
  intro K hru hle
  have hK_pos : 1 ≤ K := Nat.mul_pos hm (Nat.factorial_pos _)
  have hφu : iterHom φ (K + 1) u = φ u := by rw [iterHom_succ, hru]
  rw [hφu] at hle ⊢
  have hall : ∀ t : ℕ, u ≤ iterHom φ t u := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact hle.trans (φ.monotone ih)
  have hback : φ u ≤ u := by
    calc φ u ≤ φ (iterHom φ (K - 1) u) := φ.monotone (hall (K - 1))
      _ = iterHom φ ((K - 1) + 1) u := rfl
      _ = iterHom φ K u := by rw [Nat.sub_add_cancel hK_pos]
      _ = u := hru
  exact le_antisymm hback hle

private lemma iterHom_nice_flat_le {P : Type*} [Fintype P] [PartialOrder P]
    (hm : 1 ≤ Fintype.card P) (φ : P →o P) {u : P} :
    let K := Fintype.card P * Nat.factorial (Fintype.card P)
    iterHom φ K u = u → iterHom φ (K + 1) u ≤ u → iterHom φ (K + 1) u = u := by
  intro K hru hle
  have hK_pos : 1 ≤ K := Nat.mul_pos hm (Nat.factorial_pos _)
  have hφu : iterHom φ (K + 1) u = φ u := by rw [iterHom_succ, hru]
  rw [hφu] at hle ⊢
  have hall : ∀ t : ℕ, iterHom φ t u ≤ u := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (φ.monotone ih).trans hle
  have hback : u ≤ φ u := by
    calc u = iterHom φ K u := hru.symm
      _ = iterHom φ ((K - 1) + 1) u := by rw [Nat.sub_add_cancel hK_pos]
      _ = φ (iterHom φ (K - 1) u) := rfl
      _ ≤ φ u := φ.monotone (hall (K - 1))
  exact le_antisymm hle hback

private lemma exists_maximal_finset {P : Type*} [PartialOrder P]
    (s : Finset P) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ y ∈ s, m ≤ y → y = m := by
  have haux : ∀ (k : ℕ) (x : P), x ∈ s → (s.filter (fun y => x < y)).card ≤ k →
      ∃ m ∈ s, ∀ y ∈ s, m ≤ y → y = m := by
    intro k
    induction k with
    | zero =>
      intro x hx hcard
      have hemp : s.filter (fun y => x < y) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨x, hx, fun y hy hxy => ?_⟩
      by_contra hne
      have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm hne)
      have hmem : y ∈ s.filter (fun z => x < z) := Finset.mem_filter.mpr ⟨hy, hlt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty y hmem
    | succ k ih =>
      intro x hx hcard
      by_cases hne_filt : (s.filter (fun y => x < y)).Nonempty
      · obtain ⟨x', hx'⟩ := hne_filt
        rcases Finset.mem_filter.mp hx' with ⟨hx's, hxx'⟩
        have hssub : s.filter (fun y => x' < y) ⊂ s.filter (fun y => x < y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun heq => ?_⟩
          · rcases Finset.mem_filter.mp hy with ⟨hys, hx'y⟩
            exact Finset.mem_filter.mpr ⟨hys, hxx'.trans hx'y⟩
          · rw [← heq] at hx'
            exact lt_irrefl x' (Finset.mem_filter.mp hx').2
        have hlt_card := Finset.card_lt_card hssub
        exact ih x' hx's (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_filt
        refine ⟨x, hx, fun y hy hxy => ?_⟩
        by_contra hne
        have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm hne)
        have hmem : y ∈ s.filter (fun z => x < z) := Finset.mem_filter.mpr ⟨hy, hlt⟩
        rw [hne_filt] at hmem
        exact Finset.notMem_empty y hmem
  obtain ⟨x, hx⟩ := hs
  exact haux (s.filter (fun y => x < y)).card x hx le_rfl

private lemma exists_minimal_finset {P : Type*} [PartialOrder P]
    (s : Finset P) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → y = m := by
  have haux : ∀ (k : ℕ) (x : P), x ∈ s → (s.filter (fun y => y < x)).card ≤ k →
      ∃ m ∈ s, ∀ y ∈ s, y ≤ m → y = m := by
    intro k
    induction k with
    | zero =>
      intro x hx hcard
      have hemp : s.filter (fun y => y < x) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨x, hx, fun y hy hyx => ?_⟩
      by_contra hne
      have hlt : y < x := lt_of_le_of_ne hyx hne
      have hmem : y ∈ s.filter (fun z => z < x) := Finset.mem_filter.mpr ⟨hy, hlt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty y hmem
    | succ k ih =>
      intro x hx hcard
      by_cases hne_filt : (s.filter (fun y => y < x)).Nonempty
      · obtain ⟨x', hx'⟩ := hne_filt
        rcases Finset.mem_filter.mp hx' with ⟨hx's, hx'x⟩
        have hssub : s.filter (fun y => y < x') ⊂ s.filter (fun y => y < x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun heq => ?_⟩
          · rcases Finset.mem_filter.mp hy with ⟨hys, hyx'⟩
            exact Finset.mem_filter.mpr ⟨hys, hyx'.trans hx'x⟩
          · rw [← heq] at hx'
            exact lt_irrefl x' (Finset.mem_filter.mp hx').2
        have hlt_card := Finset.card_lt_card hssub
        exact ih x' hx's (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_filt
        refine ⟨x, hx, fun y hy hyx => ?_⟩
        by_contra hne
        have hlt : y < x := lt_of_le_of_ne hyx hne
        have hmem : y ∈ s.filter (fun z => z < x) := Finset.mem_filter.mpr ⟨hy, hlt⟩
        rw [hne_filt] at hmem
        exact Finset.notMem_empty y hmem
  obtain ⟨x, hx⟩ := hs
  exact haux (s.filter (fun y => y < x)).card x hx le_rfl

section ProductSetup

variable {P Q : Type*} [Fintype P] [PartialOrder P] [PartialOrder Q]

private def expK (P : Type*) [Fintype P] : ℕ :=
  Fintype.card P * Nat.factorial (Fintype.card P)

private def gq (g : P × Q →o P × Q) (q : Q) : P →o P where
  toFun p := (g (p, q)).1
  monotone' p₁ p₂ hp :=
    (Prod.le_def.mp (g.monotone (show (p₁, q) ≤ (p₂, q) from ⟨hp, le_rfl⟩))).1

private def fp (g : P × Q →o P × Q) (p : P) : Q →o Q where
  toFun q := (g (p, q)).2
  monotone' q₁ q₂ hq :=
    (Prod.le_def.mp (g.monotone (show (p, q₁) ≤ (p, q₂) from ⟨le_rfl, hq⟩))).2

private def rq (g : P × Q →o P × Q) (q : Q) : P →o P :=
  iterHom (gq g q) (expK P)

private def fq (g : P × Q →o P × Q) (q : Q) : P →o P :=
  iterHom (gq g q) (expK P + 1)

private lemma rq_mono_q (g : P × Q →o P × Q) {q₁ q₂ : Q} (hq : q₁ ≤ q₂) (p : P) :
    rq g q₁ p ≤ rq g q₂ p :=
  iterHom_mono_map
    (fun u => (Prod.le_def.mp (g.monotone (show (u, q₁) ≤ (u, q₂) from ⟨le_rfl, hq⟩))).1)
    (expK P) le_rfl

private lemma fq_mono_q (g : P × Q →o P × Q) {q₁ q₂ : Q} (hq : q₁ ≤ q₂) (p : P) :
    fq g q₁ p ≤ fq g q₂ p :=
  iterHom_mono_map
    (fun u => (Prod.le_def.mp (g.monotone (show (u, q₁) ≤ (u, q₂) from ⟨le_rfl, hq⟩))).1)
    (expK P + 1) le_rfl

omit [Fintype P] in
private lemma fp_mono_p (g : P × Q →o P × Q) {p₁ p₂ : P} (hp : p₁ ≤ p₂) (q : Q) :
    fp g p₁ q ≤ fp g p₂ q :=
  (Prod.le_def.mp (g.monotone (show (p₁, q) ≤ (p₂, q) from ⟨hp, le_rfl⟩))).2

private lemma rq_idem (hm : 1 ≤ Fintype.card P) (g : P × Q →o P × Q) (q : Q) (p : P) :
    rq g q (rq g q p) = rq g q p :=
  iterHom_idempotent hm (gq g q) p

private lemma rq_fq_comm (g : P × Q →o P × Q) (q : Q) (p : P) :
    rq g q (fq g q p) = fq g q (rq g q p) := by
  unfold rq fq
  rw [← iterHom_add, ← iterHom_add, Nat.add_comm]

private def IsUpSFence (g : P × Q →o P × Q) (n : ℕ) (a : Fin (n + 1) → P) (q : Q) : Prop :=
  (∀ i : Fin n, if Even i.1 then a i.castSucc ≤ a i.succ else a i.succ ≤ a i.castSucc) ∧
  fp g (a 0) q = q ∧
  (∀ j : Fin (n + 1), 0 < j.1 → rq g q (a j) = a j) ∧
  fq g q (a (Fin.last n)) = a (Fin.last n)

private def IsDownSFence (g : P × Q →o P × Q) (n : ℕ) (a : Fin (n + 1) → P) (q : Q) : Prop :=
  (∀ i : Fin n, if Even i.1 then a i.succ ≤ a i.castSucc else a i.castSucc ≤ a i.succ) ∧
  fp g (a 0) q = q ∧
  (∀ j : Fin (n + 1), 0 < j.1 → rq g q (a j) = a j) ∧
  fq g q (a (Fin.last n)) = a (Fin.last n)

private lemma exists_upSFence (hP : FPP P) (hQ : FPP Q) (g : P × Q →o P × Q) :
    ∃ (n : ℕ) (a : Fin (n + 1) → P) (q : Q), IsUpSFence g n a q := by
  obtain ⟨p₀⟩ := nonempty_of_fpp hP
  have hm : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨p₀⟩
  let Ψ : Q →o Q :=
    { toFun := fun q => fp g (rq g q p₀) q
      monotone' := fun q₁ q₂ hq =>
        (Prod.le_def.mp (g.monotone
          (show (rq g q₁ p₀, q₁) ≤ (rq g q₂ p₀, q₂) from ⟨rq_mono_q g hq p₀, hq⟩))).2 }
  obtain ⟨q, hq⟩ := hQ Ψ
  let a₀ : P := rq g q p₀
  have ha₀_r : rq g q a₀ = a₀ := rq_idem hm g q p₀
  have ha₀_fp : fp g a₀ q = q := hq
  obtain ⟨z, hz⟩ := hP (fq g q)
  have hz_r : rq g q z = z := (iterHom_nice_fix hm (gq g q) hz).1
  have hR : FPP { p : P // rq g q p = p } := fpp_retract hP (rq g q) (rq_idem hm g q)
  obtain ⟨n, c, hc0, hcl, hchain⟩ := exists_upChain_of_fpp hR ⟨a₀, ha₀_r⟩ ⟨z, hz_r⟩
  refine ⟨n, fun j => (c j).1, q, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hchain i
  · dsimp
    have h0 : (c 0).1 = a₀ := congr_arg Subtype.val hc0
    rw [h0]; exact ha₀_fp
  · intro j _
    exact (c j).2
  · dsimp
    have hl : (c (Fin.last n)).1 = z := congr_arg Subtype.val hcl
    rw [hl]; exact hz

private lemma shorten_upSFence (hm : 1 ≤ Fintype.card P) (hQ : FPP Q)
    (g : P × Q →o P × Q) {n : ℕ}
    (hex : ∃ (a : Fin (n + 2) → P) (q : Q), IsUpSFence g (n + 1) a q) :
    ∃ (d : Fin (n + 1) → P) (y : Q), IsDownSFence g n d y := by
  let S : Finset P := Finset.univ.filter fun p =>
    ∃ (a : Fin (n + 2) → P) (q : Q), IsUpSFence g (n + 1) a q ∧ a 1 = p
  have hS_ne : S.Nonempty := by
    obtain ⟨a, q, haq⟩ := hex
    exact ⟨a 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, q, haq, rfl⟩⟩
  obtain ⟨pmax, hpmax_mem, hpmax_max⟩ := exists_maximal_finset S hS_ne
  rcases (Finset.mem_filter.mp hpmax_mem).2 with ⟨a, q, ⟨hch, hfp0, hr_all, hfq_last⟩, ha1_eq⟩
  have ha01 : a 0 ≤ a 1 := by
    have h0 := hch (0 : Fin (n + 1))
    simpa using h0
  have hq_le : q ≤ fp g (a 1) q := by
    calc q = fp g (a 0) q := hfp0.symm
      _ ≤ fp g (a 1) q := fp_mono_p g ha01 q
  obtain ⟨y, hqy, hfp_y⟩ := exists_fixed_ge hQ (fp g (a 1)) hq_le
  let a' : Fin (n + 2) → P :=
    Fin.cons (α := fun _ => P) (a 1) (fun k : Fin (n + 1) => rq g y (a k.succ))
  have ha'_0 : a' 0 = a 1 := rfl
  have ha'_succ : ∀ k : Fin (n + 1), a' k.succ = rq g y (a k.succ) := fun _ => rfl
  have ha1_le_a'1 : a 1 ≤ a' 1 := by
    have hr1 : rq g q (a 1) = a 1 := hr_all 1 (by simp)
    calc a 1 = rq g q (a 1) := hr1.symm
      _ ≤ rq g y (a 1) := rq_mono_q g hqy (a 1)
      _ = a' 1 := rfl
  have ha'_up : IsUpSFence g (n + 1) a' y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, Even.zero, ↓reduceIte]
        exact ha1_le_a'1
      · intro k
        have hprev := hch k.succ
        have hc1 : a' k.succ.castSucc = rq g y (a k.succ.castSucc) := rfl
        have hc2 : a' k.succ.succ = rq g y (a k.succ.succ) := rfl
        rw [hc1, hc2]
        split_ifs at hprev ⊢ with hev
        · exact (rq g y).monotone hprev
        · exact (rq g y).monotone hprev
    · rw [ha'_0]; exact hfp_y
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro hj; exact absurd hj (lt_irrefl 0)
      · intro k _
        rw [ha'_succ]
        exact rq_idem hm g y (a k.succ)
    · have hlast_eq : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [hlast_eq, ha'_succ, ← hlast_eq]
      set u := a (Fin.last (n + 1))
      have hu_le : u ≤ fq g y u := by
        calc u = fq g q u := hfq_last.symm
          _ ≤ fq g y u := fq_mono_q g hqy u
      have hru_le : rq g y u ≤ fq g y (rq g y u) := by
        calc rq g y u ≤ rq g y (fq g y u) := (rq g y).monotone hu_le
          _ = fq g y (rq g y u) := rq_fq_comm g y u
      exact iterHom_nice_flat_ge hm (gq g y) (rq_idem hm g y u) hru_le
  have ha'1_mem : a' 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a', y, ha'_up, rfl⟩
  have ha'1_eq : a' 1 = a 1 := by
    rw [ha1_eq] at ha1_le_a'1 ⊢
    exact hpmax_max (a' 1) ha'1_mem ha1_le_a'1
  let d : Fin (n + 1) → P := fun k => a' k.succ
  refine ⟨d, y, ?_, ?_, ?_, ?_⟩
  · intro k
    have hstep := ha'_up.1 k.succ
    have hd1 : d k.castSucc = a' k.succ.castSucc := rfl
    have hd2 : d k.succ = a' k.succ.succ := rfl
    rw [hd1, hd2]
    have hpar : Even (k.succ : Fin (n + 1)).1 ↔ ¬ Even k.1 := by
      rw [Fin.val_succ, Nat.even_add_one]
    by_cases hev : Even k.1
    · have hnot : ¬ Even (k.succ : Fin (n + 1)).1 := hpar.not.mpr (not_not.mpr hev)
      rw [if_pos hev]
      rw [if_neg hnot] at hstep
      exact hstep
    · have hev' : Even (k.succ : Fin (n + 1)).1 := hpar.mpr hev
      rw [if_neg hev]
      rw [if_pos hev'] at hstep
      exact hstep
  · have hd0 : d 0 = a 1 := ha'1_eq
    rw [hd0]; exact hfp_y
  · intro j _
    exact ha'_up.2.2.1 j.succ (Fin.succ_pos j)
  · have hlast : d (Fin.last n) = a' (Fin.last (n + 1)) := rfl
    rw [hlast]; exact ha'_up.2.2.2

private lemma shorten_downSFence (hm : 1 ≤ Fintype.card P) (hQ : FPP Q)
    (g : P × Q →o P × Q) {n : ℕ}
    (hex : ∃ (a : Fin (n + 2) → P) (q : Q), IsDownSFence g (n + 1) a q) :
    ∃ (d : Fin (n + 1) → P) (y : Q), IsUpSFence g n d y := by
  let S : Finset P := Finset.univ.filter fun p =>
    ∃ (a : Fin (n + 2) → P) (q : Q), IsDownSFence g (n + 1) a q ∧ a 1 = p
  have hS_ne : S.Nonempty := by
    obtain ⟨a, q, haq⟩ := hex
    exact ⟨a 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, q, haq, rfl⟩⟩
  obtain ⟨pmin, hpmin_mem, hpmin_min⟩ := exists_minimal_finset S hS_ne
  rcases (Finset.mem_filter.mp hpmin_mem).2 with ⟨a, q, ⟨hch, hfp0, hr_all, hfq_last⟩, ha1_eq⟩
  have ha10 : a 1 ≤ a 0 := by
    have h0 := hch (0 : Fin (n + 1))
    simpa using h0
  have hq_ge : fp g (a 1) q ≤ q := by
    calc fp g (a 1) q ≤ fp g (a 0) q := fp_mono_p g ha10 q
      _ = q := hfp0
  obtain ⟨y, hyq, hfp_y⟩ := exists_fixed_le hQ (fp g (a 1)) hq_ge
  let a' : Fin (n + 2) → P :=
    Fin.cons (α := fun _ => P) (a 1) (fun k : Fin (n + 1) => rq g y (a k.succ))
  have ha'_0 : a' 0 = a 1 := rfl
  have ha'_succ : ∀ k : Fin (n + 1), a' k.succ = rq g y (a k.succ) := fun _ => rfl
  have ha'1_le_a1 : a' 1 ≤ a 1 := by
    have hr1 : rq g q (a 1) = a 1 := hr_all 1 (by simp)
    calc a' 1 = rq g y (a 1) := rfl
      _ ≤ rq g q (a 1) := rq_mono_q g hyq (a 1)
      _ = a 1 := hr1
  have ha'_down : IsDownSFence g (n + 1) a' y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, Even.zero, ↓reduceIte]
        exact ha'1_le_a1
      · intro k
        have hprev := hch k.succ
        have hc1 : a' k.succ.castSucc = rq g y (a k.succ.castSucc) := rfl
        have hc2 : a' k.succ.succ = rq g y (a k.succ.succ) := rfl
        rw [hc1, hc2]
        split_ifs at hprev ⊢ with hev
        · exact (rq g y).monotone hprev
        · exact (rq g y).monotone hprev
    · rw [ha'_0]; exact hfp_y
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro hj; exact absurd hj (lt_irrefl 0)
      · intro k _
        rw [ha'_succ]
        exact rq_idem hm g y (a k.succ)
    · have hlast_eq : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [hlast_eq, ha'_succ, ← hlast_eq]
      set u := a (Fin.last (n + 1))
      have hu_ge : fq g y u ≤ u := by
        calc fq g y u ≤ fq g q u := fq_mono_q g hyq u
          _ = u := hfq_last
      have hru_ge : fq g y (rq g y u) ≤ rq g y u := by
        calc fq g y (rq g y u) = rq g y (fq g y u) := (rq_fq_comm g y u).symm
          _ ≤ rq g y u := (rq g y).monotone hu_ge
      exact iterHom_nice_flat_le hm (gq g y) (rq_idem hm g y u) hru_ge
  have ha'1_mem : a' 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a', y, ha'_down, rfl⟩
  have ha'1_eq : a' 1 = a 1 := by
    rw [ha1_eq] at ha'1_le_a1 ⊢
    exact hpmin_min (a' 1) ha'1_mem ha'1_le_a1
  let d : Fin (n + 1) → P := fun k => a' k.succ
  refine ⟨d, y, ?_, ?_, ?_, ?_⟩
  · intro k
    have hstep := ha'_down.1 k.succ
    have hd1 : d k.castSucc = a' k.succ.castSucc := rfl
    have hd2 : d k.succ = a' k.succ.succ := rfl
    rw [hd1, hd2]
    have hpar : Even (k.succ : Fin (n + 1)).1 ↔ ¬ Even k.1 := by
      rw [Fin.val_succ, Nat.even_add_one]
    by_cases hev : Even k.1
    · have hnot : ¬ Even (k.succ : Fin (n + 1)).1 := hpar.not.mpr (not_not.mpr hev)
      rw [if_pos hev]
      rw [if_neg hnot] at hstep
      exact hstep
    · have hev' : Even (k.succ : Fin (n + 1)).1 := hpar.mpr hev
      rw [if_neg hev]
      rw [if_pos hev'] at hstep
      exact hstep
  · have hd0 : d 0 = a 1 := ha'1_eq
    rw [hd0]; exact hfp_y
  · intro j _
    exact ha'_down.2.2.1 j.succ (Fin.succ_pos j)
  · have hlast : d (Fin.last n) = a' (Fin.last (n + 1)) := rfl
    rw [hlast]; exact ha'_down.2.2.2

private def HasSFence (g : P × Q →o P × Q) (n : ℕ) : Prop :=
  (∃ (a : Fin (n + 1) → P) (q : Q), IsUpSFence g n a q) ∨
  (∃ (a : Fin (n + 1) → P) (q : Q), IsDownSFence g n a q)

private lemma descend_sFence (hm : 1 ≤ Fintype.card P) (hQ : FPP Q)
    (g : P × Q →o P × Q) (n : ℕ) :
    HasSFence g n → HasSFence g 0 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    apply ih
    rcases h with hup | hdn
    · exact Or.inr (shorten_upSFence hm hQ g hup)
    · exact Or.inl (shorten_downSFence hm hQ g hdn)

end ProductSetup

theorem roddy_fpp_prod {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hfin : Finite P) (hP : FPP P) (hQ : FPP Q) : FPP (P × Q) := by
  cases nonempty_fintype P
  obtain ⟨p₀⟩ := nonempty_of_fpp hP
  have hm : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨p₀⟩
  intro g
  obtain ⟨n, a, q, hup⟩ := exists_upSFence hP hQ g
  have h0 : HasSFence g 0 := descend_sFence hm hQ g n (Or.inl ⟨a, q, hup⟩)
  have hex0 : ∃ (p : P) (y : Q), fp g p y = y ∧ fq g y p = p := by
    rcases h0 with ⟨b, y, _, hfp0, _, hfq0⟩ | ⟨b, y, _, hfp0, _, hfq0⟩
    · exact ⟨b 0, y, hfp0, hfq0⟩
    · exact ⟨b 0, y, hfp0, hfq0⟩
  obtain ⟨p, y, hfp_py, hfq_py⟩ := hex0
  have hgq_py : gq g y p = p := (iterHom_nice_fix hm (gq g y) hfq_py).2
  exact ⟨(p, y), Prod.ext (show (g (p, y)).1 = p from hgq_py)
    (show (g (p, y)).2 = y from hfp_py)⟩

end RoddyProof

theorem OMA.solution : OMA.R_mo_179790_R2.H1 := by
  intro P Q _ _ hfin hP hQ
  exact RoddyProof.roddy_fpp_prod hfin hP hQ
